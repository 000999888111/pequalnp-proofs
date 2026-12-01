import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105020__k11_aux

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

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffc0ffc000000000f000f00000000000ffc0ffc000000000f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffc0c0cccc00000000000000000000ffffc0c0cccc00000000000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffc0c0eeee00000000000000000000ffffc0c0eeee00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00aaaa0000f000f00000000000ffffff00aaaa0000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffc0cccc0000f000f00000000000ffffffc0cccc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffc0eeee0000f000f00000000000ffffffc0eeee0000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_110
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (36, 44), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (70, 102), (72, 104), (74, 106), (76, 108), (78, 110), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108)]
def r1sG : List Nat := [12, 14, 36, 38, 38, 40, 40, 42, 42, 70, 72, 74, 76, 78, 96, 98, 98, 100, 100]
def r2sG : List Nat := [44, 46, 44, 46, 102, 44, 104, 46, 106, 102, 104, 106, 108, 110, 104, 102, 106, 102, 108]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [46344348002348, 107933172378728]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c1fc07bc78c87cd5cd7fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffafbdfacafdd5cd7ff50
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (17, 81), (21, 85), (25, 89), (28, 60), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (40, 104), (41, 45), (41, 105), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 81), (69, 85), (72, 104), (73, 89), (73, 105), (76, 108), (77, 93), (77, 109), (80, 81), (80, 112), (84, 85), (84, 116), (88, 89), (88, 120), (92, 93), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 13, 17, 21, 25, 28, 29, 29, 36, 37, 40, 40, 41, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 69, 72, 73, 73, 76, 77, 77, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [44, 45, 81, 85, 89, 60, 61, 93, 44, 45, 44, 104, 45, 105, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 81, 85, 104, 89, 105, 108, 93, 109, 81, 112, 85, 116, 89, 120, 93, 124, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [111296384085096, 111447108562032]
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
  | 0, 0 => 0xff0000ffff0000ff00ffc0fc00f0fcf03cf3f0cce20f03ebcc00dbccb2deffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaab4ffff63aaff4bffc0fc55f0fcf53ff3f0cce25f17ebcc55dbccb2deffffffaae89c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (22, 86), (26, 90), (28, 60), (30, 62), (30, 94), (36, 44), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 14, 18, 22, 26, 28, 30, 30, 36, 38, 38, 40, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 70, 72, 74, 74, 76, 78, 78, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 98, 98, 98, 100, 100, 100]
def r2sG : List Nat := [44, 46, 82, 86, 90, 60, 62, 94, 44, 46, 102, 44, 104, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 86, 102, 104, 90, 106, 108, 94, 110, 82, 112, 86, 116, 90, 120, 94, 124, 104, 112, 102, 106, 114, 102, 108, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [64005253523500, 101491761639506, 101387506691184, 108002160946280, 110287719115878, 107985046219878, 108002160290920]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 47
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7868c430
  | 5, 0 => 0xae8a4d26ac3795147c20f558596c30d2
  | 6, 0 => 0xe2591e0ad53f521ecbfa0de6c9dcc0d1b7ad71a7b7613922afefc63cadb1ba19abe7c392ab9b8b0da83a19d8a419e3219cb0224b8bcd310f8870eb768329b9df817553a18091dd527bbf91bd74da41bc6c6c48bf6b69b9de6806fd8b66e4770a575783cb54c670e04b8d86624b190a204900c2cb427ffe9d3ae8338a365b98903376c0a42f2285752f03933028dd5a3c233de51b1c041e2e15f839c6135a9b850be9289f0882b9170794ed70055a1b15050de290025151a70114de3f
  | 7, 0 => 0xef1d8f74c9dcc0d1c4b9451aafb03a389f0900429629d1cc7435522363fab46e635d6ed160b05f565f44859754c670e04d54fdfa4900c2cb44996c4834e3af232faee1db2ebb9d35183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000000aa00aa000000000154015401540154015401540154015402828282800000000282828280000000055550000555500000000000000000000aaaaaa00aaaa0000aa00aa000000000141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000
  | 0, 1 => 0x22222222222222222222222222222222000000015555555400000001555555542828282828282828282828282828282d5555555555555555555555500000000aaaa0000aaaa0000aaaa0000aaaa000111111111111111100000000000000002aaaaaaa800000002aaaaaaa8000000055555555555555550000000000000000
  | 0, 2 => 0x8888808088888080888880808888808001540154015401540154015401540156222222222220000222222222222000000005555000055550000555500005555888888888888888888880000888800015555555511111110000000000000000282828282aaaaaaaa82828282aaaaaaa80000000000000005555555555555555
  | 0, 3 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaab55555555111111115555555511111112222222200000000222222220000000050505050505050505050505000000000a0a0a0a0a0a00000a0a0a0a0a0a0000154015401555555555401540155555554888888888888888aaaaaaaaaaaaaaaa91111111111111110000000000000000
  | 0, 4 => 0xaa88aa88aa88aa88aa88aa88aa88aa8955555555555555554141414141414142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a404040404040404040404040404040400000aaaa0000aaaa000000000000000141414141010101014141414101010102aaaaaaaa82828282aaaaaaaa828282855555555555500000000000000000000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0155415541554155415541554155415542aaaaaaaaaaaaaaaaaaa80002aaa800055555500555555005555550055555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x2c614029490c204851c204011461410045
  | 6, 0, 0 => 0x2c608f388624205620464092c20566246141508624b1825486409182054624b1824c8624b182052624b1853c8624608f204624b19104864092c608f62c608e20a624b1c220a624604d204630b1820406
  | 6, 0, 1 => 0x84b1850486409182044624b18206067c9182048678b182748624608100462c6441388624b19c048624b19b04862da081388624b18504866492c6088624b18221864092c6081624b1825c8624b1415886
  | 6, 0, 2 => 0x24b18520a6242056508624b1a5908624b18134862c6141388624b1c50486247081204624608f508640b18204e64092c70816246081223624604d50862c6141200624b1a2048624b18f3486
  | 7, 0, 0 => 0x8492c608121c92ea18204872692c608121c9a0b182048724b18204f21c92c608190870092c61412180246081204601024b18205892c694204873092c608121c92c608120a724b18205d21c92e7182048724b1a608121c024b1820486
  | 7, 0, 1 => 0x24608150860092c604d219024b182048724b18204801c92eb1820487
  | 8, 0, 0 => 0x24b1820486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781e00003c3f1e078f3e000000781c0003fc0000000000ff00781e00383338c1e07eb1c00dbe659b7bfc0000000000
  | 0, 1 => 0xe3ff2419a648403fffe0000ff1f331cf87e053ffffffffff0000ff007fe03f070036e000000ff00007fffc03fffffe000000
  | 0, 2 => 0xc36641b7bfc3c0e1f870c1c00006659b73fc03fe007f031c00dbe640373fc036e000000e0ffff8781ffc000001ffffff
  | 0, 3 => 0xff007fffffffc036fffffde1c0000665980383338c1e0700e0cc000781fa003ffffe078ffe3ff247ffffff8ffc90000000
  | 0, 4 => 0x1cf0fffe5fbfffffffe1e07ebfcccfbe7d9ffc00030c1806caff00ff800000380030c1e07caffcce37ffffaffffc00000000
  | 0, 5 => 0xfffffff81e3cf83f3fdfe7ffbffffffffe03f003fff1fff8ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49a0b47a9ed8d27c3f1ea7bf3e488a22f8bd8e4bfd2755809cdbfffdfffefff93338cbe2feb3c55dbe659b7bfeaad955d400
  | 0, 1 => 0xc3aa2419a648401552600009c1b331cd074053ffffffffffff92ff49ffe03f0f1576f11449cffaab67fffd8fffffff55d49c
  | 0, 2 => 0x3455cbe649b7ad83c0e15840c3c55dbe659b79b402d8007f033c55dbe651373ffffff55d49ce4ddebaf8bffc000000aa2b63
  | 0, 3 => 0x92ff49ffeafffffffffffffff3c0092665990b93338cbe2febe4cce32f8bfad27d7f7ea7bffc3aa243baed8f0ea890449000
  | 0, 4 => 0x7df5fffedfffffffffffffffffcddfbefdbffc91130c9826ca6d00b6001500393338cbe2febffeef77ffffafffffff55d49c
  | 0, 5 => 0xfffffffffffffb7f3fdfe7ffbfffffffff53f36ffff7fffbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
  | 6 => 16
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74b07a50419cdf9a12721a0e6b718be26f556cd20e4d54fdfa47d0e34d47bbcfcf447971ea20b6c2f51f376cbd14e06d2410878fbf0bd32a630242f662
  | 7, 0 => 0xa6db65159eb586be6b3ea2112cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5599
  | 7, 0 => 0x2f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (17, 81), (18, 82), (19, 83), (21, 85), (22, 86), (23, 87), (25, 89), (26, 90), (27, 91), (28, 60), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (65, 81), (66, 82), (67, 83), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 116), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 66, 67, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 84, 84, 84, 88, 88, 88, 92, 92, 92, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [44, 45, 46, 47, 81, 82, 83, 85, 86, 87, 89, 90, 91, 60, 61, 93, 62, 94, 63, 95, 44, 45, 46, 102, 47, 103, 44, 104, 45, 105, 46, 106, 47, 107, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 81, 82, 83, 85, 86, 102, 87, 103, 104, 89, 105, 90, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 81, 82, 112, 85, 86, 116, 89, 90, 120, 93, 94, 124, 104, 112, 105, 113, 102, 106, 114, 103, 107, 115, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [65109076895788, 101496073384018, 87115347602536, 109248120377712, 109088871033958, 109105983663208, 111391525710950, 109247986028912, 61968311210344, 87098167209062, 46344364845356, 97080846996818, 62901463967276, 111391527686758, 101391818370160, 111305745131564, 61797657306668, 101491778474322, 109105984318568, 92665620615506, 111477425056870, 84907731604072, 109248489345362, 111391644477521, 111305005542504, 109088869526630, 82717300895336, 111447142116464, 87099190619238]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 51
  | 6 => 346
  | 7 => 1755
  | 8 => 852
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa65d5ff1
  | 5, 0 => 0xffafa705f4d0a0f0f2ed473ae8313e46e250ce5ee0ed578fe0372dabdba03756d98e9e0fd63a948bd5eb1ef8d3f4deeed080fba2c886eb07c8084f92b88cabf7b262a461aee6cef0a4047169a160f99492fd0730917089c68ba5f03282032619815b706880d542947af82f3679615fcd77430e08745bffc262a249975e921eb95e89e83953b7347e4862880342ca20b0406877683afb877136eb5c933687b838311d87c92def7e9c2a477cb71d1827651a3db49619f8b9c0168837d214a082380f81e04e0e8e27370160c0c4
  | 6, 0 => 0x3148fe66314192cb311d87c92f8615a62f14a8b52da9c48b2cec4f542cc355662922c18327ee8e2f271a981a26cfce3e26843e74255d11492540b77c24f23eb92448d3a72216e9da2077854e1ff9a0601c478a001b84a8901b6d6b571ac365bb1a5272321a11743c19e6ffca1849ce9518218f1817f6bf5a17e4c60e1780bde3175289f316bee7c61641fefc14fd1ab313fab6d21392437d12ce208c11ecef2f11b2202f10f4f5070f900cf80e3a3db00e009ba00dcaed1a0d6a97e80ceecbd40c928f3b0b81095d0abf11e90a1ac7250937935f0554e17a051c934004620d59044bd92203eb20ac03690d9c029db88301c6b55201b1e652011b1101006ca9c1
  | 6, 1 => 0x6d6d0d9f6d4d492d6c506db96a8a9dcc69eb2818673460e1663aeb2465e6808465a7e377659ca9d3641d8ae3622bb4b861796c3360d63ba460cd4dcf5f119dbe5f0090775e3b02525e336ffd5d54dc6b5c4808005c2a33395bd57d6859d4c78a597f5b98594311d45926053c591270ca57f7c84e5730dc3756e712f6563a7fca550c9c45531fc35f512bf4a150e4060e4ce779a24bef95cd4a3ba7b54a219f0048935973478f415146ad9926453e85d1423904f1421bf44740c67b653dedfaa33cebf6543ce6f2443c76c8bd3c43a4023c109a193bf173d3391c7214390b7d75386e5ce637e1ea7f376adb983736cf1e3701c371346ee7f0343da6613416897e
  | 6, 2 => 0x95d39c859432721f93048e9a90c23d7690914a788ff88f618fe0c3ba8f3e41808de1ad4a8dd644568d8d42aa8d277b3c8cf978fa8cdb9e198bac8dc68b47354d8ae9cad589725a0e87ef30ba87ee03568784a5ab8732e838868b4bc885ee366085e1c4788594411284c119e5828f471681bebe2b802fb13480079fcc7fd352917f5402487d9277887a1b28a0789afcba786af66678484cbd76a51748768d1777763caf5a7630c1e075ce4adb759866ed756cf263753344e47475fd167435e3727416b20b7284ae67720da31a718fc5697160cb437096cdb57031d4a86f757dd26f617d356f37efc86f10e33a6eb166c06e9306dc6e429ebf6ddfdb306dc6e665
  | 6, 3 => 0xc724a0ebc4687a6dc452942ec405e489c3314cd0c18e893ec0d5dfb7bfbf5bd4bf575509bf387aabbe8fdb7ebe8a8021be4f88edbd42ee1abaab50c0baaa4868b96108cfb896f78ab85dcfd1b7925ff3b6e7e13eb633bd6fb5f6372cb44cc998b390459ab36cc8c7b3444b07b1c02771b122341ab1191c34b0b84bc0b04d615ab0488bacb0251291af43f27daed045c4ae8b4903ae5aedfeadf4fb33adc5f7c0acea3d17ac3abe0dac0653dcab5e4376ab4085f1aadda485a9bdbd39a8bade5ba85350bfa82c389fa80d477ba5d7a224a52c5336a48091cba43806f8a2a45512a14de9a8a03c5d079e3a1f7d9d2063fc9c696d6b9a19cac696966c9f960bf333
  | 6, 4 => 0xf029d91eedbc9b7ced9dd6f6ec5ae0acebf95654ebbdea15eb7a25f3eb44f827ea21b9eee8eddabde8d7dbe9e83c5467e7c7b587e76ddbd1e74f12ace704dad0e6e721bfe68c665de6242af4e499f4b8e4763a89e38830c1e387f68de32aa96de2aed25be2960016e27c3b7fe020763edff7dfd6df4548b4dc09b710daf6f65dda44a1fbd9b24a20d86506d6d7e34e68d678d52ed65c9e58d634ea11d621ffadd5fee074d5b20becd5af3361d58ea666d4ecb1fdd4b0730fd4a31c5ad3356cd7d27f9711d26ab654d2326a0cd12d4ba0d0fad5c1cdb522c6cd5624eacc545500cc4ca4c9cbd1ca3bcba03e48c9a55bdac9502930c8f613f3c7b96c6fc75165a4
  | 6, 5 => 0xfdb64f23fd58ce12fd0bb961fc51c887fa994f3bfa7027b4fa0045b7f8cf69ecf8729926f8461c88f7366ab9f73412daf55d3f34f4a3ba93f490ecd5f4433438f424a99df3f366eff390c989f361c706f347006ef33ec9eef31ca395f3144b97f18a18adf0f62d85
  | 7, 0 => 0x755a6990752c6750748f83707053bda0700f42e06eb86ba06e007f306cb4f9006a874ac0679547206702c4b0653f5a3060dadcc05f27b2705eac9b805d5497305cc4ed205b0d54a05a1098905a057010562d82e055d15d70554e17a05386cf705356f3f052e909a04c274a2049c212e047e33be0474afa3045ad592044817e3043c606d03f8ce1903f1bc9203d1490503bd6f5703bc41f303b4ae7b03ac647f03037fac02eedcf902ed7fe902d6b59702c3a51a02c0323a02451e7e0217f6ea02091ed101dfc60501db182601d9bbc601c1c8eb01b90754018444850173efe301520e140151c7990104198300faaf1700f7f11000ed565700e3454100bd3370
  | 7, 1 => 0x107ee145107afdb30ffd77280fced2420fa5fd120f4dab8f0eb4685e0e9ae28d0e36c77e0e262e370e25d8790e150fb00e0c5a510e02eb100dba13390daa57250d69f8b30d683f020cd142340c56ccd00c5044100c49e7480c0878380bc669320ba235490ba10a2d0b6ec2710b66c6c60b37ca880b31ff410ae790840ac3c2f00abee11f0a8e0b530a75688e0a7485a10a6d8a830a5fd68b0a5460ed0a48896a0a35e04f0a16031a0a15f3e70a03363809ecdd2d09cbe13e09c44ee909928d3a098f4acd0975d7d2097151980940bd4e0935c21c0933948308fed20308b11dd40891d3ec087b508f0820541807f0224907dca6b807b3f6a507afb5330758499e
  | 7, 2 => 0x1931313f192e116019011df918b820461885cd541881bb0a183573b717e67a6017e14ca5179f56e01779615f1771ffda175e0d311727e3de171b46a81710308216f5e7c216eb16b116db87d516d4325316d2a80516b96edf16aed34e16672ff01622a10b15f90cac15e1007b15c96317159bd474158ea45c156c1f6315622a0e15611b671557faf41527cf5b14ec006314e9bf2214c0bcb214ba80641441992f14415da413f0af1b13ed383f13a74aa0139ca6bf13675ed8135ca7811354b8f5130d36ff12f0f52612a42c2b1288ee5b126ec33a12429a0512373fbc11775f70116ea4df1153214a1129b4bb111fafbe10c2f50510a1038e1092fa651090d493
  | 7, 3 => 0x21af3d442174f9112138bf5c20df12ea20b16fa020ae5540208e2214204a2fe5202744752015e9912014f6c6200418631fb56d7a1fb278471f5c86281f545e271e5468921e40eba91e2820651e22fe391e1e96c61e18285f1e15127d1e0400751df8bd821dbcaf411db97ebd1db1811b1da0b1d81d4fe97d1d2388911cd5ccc51cbc460c1ca890f01c98c68b1c8fa6e31c748d341c71e4881c60ea6b1c4c32e51c355ec21c1edb651c1dc2b11bf5e1041bc6b7121bb123a61b7772ba1b4ae3291afb2f301ad303bf1ac96d751abfa9ea1a96a62d1a8af6b41a5e9e631a5d32e51a569a3b1a4bff821a3cd7d119c3355719a37236198ad642198a6e3c1970ba1c
  | 7, 4 => 0x2b57f9062b41ce8e2b2ee6b12adb17f52a6230c02a23f4e029e3487529c92c4f29c6d0e629a05f79296ceded29118cb729018c1128e7344628c747de28c575b728b48a2f28a985ec2839bed827e363292773b8db274327e3272ca4862718bc64270fd62226fe7c9926d21f0126843e74267858ab265d765726432cd5262a02d82604191425c134f625771f2b2564635c256155802559c8a3251ff9a0251b5fbf24a7126b24982c6f249687d6246cacb8245a8f77245979bf24226c1b23f4142323daaaca234d7525233cdc41233bb58922ee679722bed46022bcc22e229e6897227764612266942f22290fc9222105b121f2035321c1a0cc21b89a8621b6d0cc
  | 7, 5 => 0x3348f76f33442022331584973315346133065c4832f95b2332e9176732bf0662328d535f328181fc328060c9325fc724323e307632268585321c2ab431e4767f31980a4b318250eb312906ef311bc6c130ea050630e893b330c18748304603d93018180a2ffe65202fa77c282fa1bc442fa1034e2f996bda2f7f32b72f48603c2f3605002f3126132f272ce72f1cdf502eea13e72edfd7012ebf4c122ea7b6542ea2529b2e44bd4a2e2af0ab2e08965c2e00737b2dfeff862dfab7c92d993d4d2d8901cd2d0bae422ce16d0d2cc663a72ca68d6a2c8ec7e42c6000622c138db52bf764412bdfc8002bdcebf62bc090202bbf38c12bb276332ba9d5592b60a86c
  | 7, 6 => 0x3df6e0883dbcd7213d6d90453d6446dd3d53f6a53d4c1ae43d45f12b3d3953f53d306db33cf23fa03cc28df53cb5178d3c763adf3c1464d73b93fa653b3bf7503b1979d33b1048693b0369a73af7f12a3acf206c3a292a323a1dda3539f0b0df39bab40c3960c47f395d73d2390150a338fb62d738c671e4388cd087386c32b738620156386169bc38433682378e1405377e35a0377b65ae37754f5e373f049537246ae436c2c61036630e69365c1b0336269e4a360c2dc635ee500e35ecdf8f35cc9a9f357581233550415f35286c363504a780350338fa34b8b30934b5acc034b1ebf2347ab70e343f2e5734126f5e33cd298a33ad0e6933a2557d3382ae1f
  | 7, 7 => 0x48471d1647e2b92d47c2e0ae47a1cc1a4734e518472c79c2472b46ac46eb99b44675e834467018b6464e6ea446250cd245beea854598f8e745553f88454df6fc453b9521452fd3f844c5664a4444f1a24428f7a4441b4f5a4417dafc43eeb5a243da3c2743a169a24398d6e6436df6ca4365acc6434ed347434e2aa4434cd3cf4345535f4336aed842e5da05428bfec142749ce7426a403241fe401641dca50e41ba6c90414eaa50413e9ec7412ec8844128b85840fc192f40d2088b40af3918405a00c34025e69b3ff426513fc23a413f8ec7693f6e21d43f66c3a93f3f760b3f0028873ec585cf3ea2494b3e956d863e7ea2cb3e60d2653e2281c93dff59f2
  | 7, 8 => 0x52f0824e52bede43523ac7af51f5741950e9c05a50d86383505c8c7950495e42503e71c650216f3b4fcd1ab84f9b58fd4f403a1f4edfaee24edf82264ec40e8a4ea53ebf4e6491014e61900b4deb255e4dd0c4fe4daf738d4d7ce0cc4d6c88044d00fea84cf52f104ce1574a4cd215fd4cafc42b4ca055284c905d3b4c83a5fa4c6437ef4c5619084c30b8a94c0247bc4bec6c984bbd02394b730a184b5bdbda4b4d97c54b4903c74ad8304c4ab495234aa335514a8353714a77870c4a6df7934a5701e54a50ca294a46492c4a38a5ba49dc731d4991c11b498c6bec495a9597494dc8ea493bd0c749372780491384b748cbf76248a0f85a486d089348529733
  | 7, 9 => 0x5d01ad505cc2d6e75cab9ecd5c6f06355c4483305beaa7ec5be1c1aa5bd7019d5bc1c96e5b72c7095b2f385c5b1e81915aed26485ac2a5795aa5c8a25a9d9cf05a9269665a53194659ed4b4759df87b459cbb91359b96e77598fc8a5596704bc593190ac592e90ce58d23770584c301f5835900e58309b8b5814b27557ef206b57e3cfd957cb3d6257beda3057973c495725f4dd571f670656ef226256c6a0c756be6d8f56b52cfd56b3e7e05690d60d567d76b855eca32755e7161055e5f96d55c0e005556ef3b35514aa7454ff352254dc619954c5c3a154b18e325497707f5410e65d5402e19b53fe502253da855c53d021ab53ba1c82539e26675392541d
  | 7, 10 => 0x67724d8767479495673be84b6714e3fa670e1cb866e94840662d4d6466183a72658e5f946569008f6566451d6548fcf36526cf0a64e4a61b649bf753648a54eb6482279c647651c3645d12ab641c574f64131d2e6412c20e64122835640a930463f6989a63e1fc9c63d7187c63686534630a18df62fb8ae562f2ad8e62ee58c062e3bf6262e09b426289c89c6247a4e86236c44d620d9e076200d96661eb1f0e61c49c5b61b207b2618ded4660938e43603392ad602730d05ffe7fcf5fa1511e5f866b755f57bf115f24d4995f2124865efdb0f25eec8e9d5ec709475e8b0b645e240f755e21f32a5dcbf7145d745ae15d6411ef5d557ca95d378f395d1c1ebf
  | 7, 11 => 0x708c04e0706e71057063380a70509656703d20ac702f26526ff9f4c36fe505636f9e785b6f80bd8a6f18b6bf6f0d31046eefc5bd6ee65a116e94f23d6e93a4626e6f9abb6e57fb536e3ddf2d6e3170506d5cf94d6cfe579d6cf2899a6cec92016ce793366cba44456c6bae5c6c30ddd46bf508ef6bcc5de36bc734426bc2002f6bb1d24d6ba53ddb6ba157646b9178b06b68de716b57f8976b3c4b4b6b34f9f16b1e4e316b141f176b12ba756af5956d6af45aa56af395f56add70fe6a77507169fd81c769fa57be69a3cd406947f5496937a9b76931d8966929db1068f762776897b12f6884795d6869cbd068352a2c67ed2e8267b06867679e9220679d2e7c
  | 7, 12 => 0x7ae5581c7abc8ee47a7966027a12264779f31e1879bc33b4799459167963ace779269ed07923b56e78cf450c78c7fc7178b96292788830f178804a3378756459786f60a9786ac26e783dceec783c078d77e533ec77a16187776eb770776d562d776a2bd97756b3d077311d347708dc6a76f2570576b53c2b76b425d47696386475be4e067591086a7570a549754e146e751f57d87501708f74c34c0c748ce2ca744c28c0743ee0ce74371f617431651f7413f5e473fcdb2e73ec8ea573a44a19738459b973803e2a737288607318b350730c334172fb49e7727c2282721d0e8e721be5d97207a266713c407e713b1685710157bd70f9077f70e33d0a7090f0a7
  | 7, 13 => 0x8374db65836bd5b083631c428334e44f83337b9382cc9c9f82c43cda82afd579828287ca82649a208255a15a8251718982483f678246c9418215a08081ff735b81c1eef581a8115581a401858191f8fd817ed132817b5ce48159c9f08142ead881141d2980e0b2c680b06233803dad8d7fefb15a7fa2c0f47edf79a77ebd748f7ea358697e8a63617e836c017e70ae527e69d7817e36f1407e0913087e01dd267dea627d7dd0fff87dbea5f77d7f39fa7d76847c7d5c7fdc7d13eaf27d0d2faf7d07e4427cff4c067cb92cc77c5e48357c5a822b7c4de4f57c2e1b827c09507f7c06d0a07be512117bdf8ad87b4e07a07b35e3317b32b7c17b20877f7b205a2c
  | 7, 14 => 0x8ebddac68e999fa78e756af48df9a34c8deb1aab8dc931fe8dc0145e8dbefc988d32f1478d2739828d1a424e8ce6217b8cadea3e8c2d8d838c1c911a8bfcc3db8bc319758bb8ea5b8bac6ce18b9e6bf88b88bec28b6ea78d8b1f3aef8ab5742a8ab0e49f8aa9e6148a99bfb08a36db3189fc154189f3052f89e0e4fd89c92623898c180c8973e9a48961623c88dc4f8288b31da2883da61f880cee8687ef607b87e2a9a88799327c875bae1686a4b7d68687d54986815118861c2e0f85c8c27185c8c0fd859514ce851b1d0784b54a5f84a2a973848f91948486c7e0847892e4845e76be842f6702840328a08400712083c67bf483bb23a98395fa1283779b3f
  | 7, 15 => 0x971b8fdd9709c67597014a5796e4dc7b96b83d52969971e3969687e3967d0def9672941d965861a196165ce196150724960312b095e573ed95c3dd109575994b95738f3a956579cb94d02aed949283629461ef54945fb2449412708293eac5e893da54a193b304ab934592199329b468931b15cd92e1d69b92c1d9d2929de29c928f37499248a434922dee379205fc0f91e919b991d10b0191b509e091abe7fd91945fd9918fb3069181ceca91748ace915603d991462c029113a2ba90fb7e4b90faa97290f0952e90e2054e909ecb799063591e90611f768fd08eb88fb7e0da8f9491018f8444788f4736618f2e7d108f190fad8f156fc48f0d1f5a8ee2aa71
  | 7, 16 => 0x9ecfa8da9ead82819e8747f99e5a14da9e57715f9e55863e9e3c8ef89e176ecb9e0341399dede79d9ddcb58b9da4174a9d8d93ed9d7f04d19d6834e89d3bb7589d1ccf2c9d16fe069cc42ee09cbc98229ca0039b9c8b4a339c8253ef9c5b6d219c1b8ba89c115c8e9c0dd3d39be130f59bc552c39bbab80a9b92527f9b7673659b6abb3c9b33c62d9aff38ec9afabf3e9add7a5d9a9c48d39a772f7a9a757b5a9a74c3bf9a71029c9a5d01ff9a552cae9a383f6a99ae648c999572f699890587996de2db9916efcd98f066f0987b95bc987606ad984822e49846992d983c5c47981c1dba97d5e87897cdb1f8974ec9019748622597457b0a9733912197258909
  | 7, 17 => 0xa736751fa71f529ca71f4004a6eefa16a6b6f0c2a6a94daca6a2b598a681b707a66ecf14a638dc61a6058265a60106a0a5f12649a5eb437ea5ce3509a5b7f42ea59373e9a59124a3a586cc79a56f79faa5577d20a5034202a4a026aea46ae2b5a45feeeda454e127a44f2b4aa42815cfa3f43a8ba3f279daa3b43106a385af78a30fcab5a302407da2c9a55ca2202828a1ff4b3ca1f52c42a1bba7cca1b8e86da1aaaf8fa1805d3ea179265ca14e09a6a13f318da1237ddaa0f7dba7a0c6f477a0c698b2a0ba5741a0afa15aa0801229a0627d54a03607f4a00816c69f73db939f7181e09f3b1ca49f31683c9f2dd7079f2837459f1579969f124fce9ef1b541
  | 7, 18 => 0xb04110c1afbc9eafafa7b9d8afa095e0af6debc9ae996afaae41a896ae3e1debae35986fae322b3fadf88a58adcaebecadb20ffaad87244fad5428b2ad49e388acb0f4eaac9d4b7eac82173dac65e7a8ac5bd2c7ac564c50ac4cfaaeac36814cac2c6002ac132a3dac0faa16ac05a4c8abbc4773aba21d90aba17a17ab74cbc3ab5dfb1eab392a54ab2b35feab0778a8aaa4d52daa9beeebaa9420a4aa908ed3aa735ec5aa4ede5daa1d5a1caa06d6bfa9f833afa9f54c86a9e9659da9e1cf85a9de09e9a9b0b1b9a9472e0fa8e27163a8bade5ba8a77888a88774eca884c648a881cff4a8487c74a8472532a83e9595a833fadca82e5aaba7b04a97a79f75ed
  | 7, 19 => 0xbacbd0f8ba5b84a5ba4748c1ba307dcfba2541ddb9ef2732b9b17a84b9953234b951b987b8f8f515b8ec665fb8dfe71fb8d0c4b4b8b484ffb888c774b84bc6d0b846c6edb8230006b7ec05d7b7a1f54db789a7bfb77caf05b75ffb31b75d0896b754e947b710088cb6a0808bb60c7992b5e996d6b5b29e4eb5a06572b56f331db55bb435b54488cab5371cfab532e75fb500b7beb4ca88c3b4b86120b46dded8b457cfefb3dd09e5b3d7dd0cb3ce7facb3532f07b3370593b32dd002b2d52205b287db5cb2789a5bb23aac22b21ad128b2115aa0b20a6775b2050e1db1da3ee7b1d6f7a8b1a6cc0fb186d092b0eb5c7fb0c05a58b0b4eef6b0ad722cb083ae49
  | 7, 20 => 0xc3246cf4c2e1893ec2d18c7bc25b691bc1ef4465c1e36010c1dcdf04c1d8c557c1ae50e5c17e92afc165eadcc1609695c1322c55c0f7b388c0f11e14c0d6131ac0d112c1c0c99b53c0923a5dc05b6139c047c27ec0026716bff543c6bff34b80bfeee4c2bfed5b53bfcc71d9bfb67be1bf74741ebf40bc43bf2df6e9bf16cc31bf0d2c90bebb03bdbea80c7dbe7db39cbe6838b1be6689b1be568689be455becbe2daaedbe001364bdc48788bdbbc94abd8c3613bd816734bd166e26bd0e7074bcf52ed7bce80808bcb49530bc85fc39bc73ae18bc346a2ebc21c0afbbe8989fbbe2090bbbd88bbfbbc3745abbbb3b4dbb53d56dbb3418a8bb0ccadcbace1b3b
  | 7, 21 => 0xcd368637cd2dcdf1cd2b12f3cd1e72efcd092c9eccc34049cc9c318dcc669e25cc478247cc3ff22ccc057ca9cbdca1b1cbaf31f0cba5110dcb6c5fcccb37e1d1cb214f4fcac0fde1ca9d12e7ca76502aca6ad993ca631999c9e3a425c9da876dc952a32ec945605bc9172d44c8d67235c8c84686c89edef2c89041a3c8566380c83e3575c7d6f5bac7adb006c793c55ac7701672c715877cc6f73aa8c6f2a4f0c6c2a7c0c6aa4da9c661a852c62e0a1fc61e73d1c5fc4864c5f8d7a5c5ce7ccec56630fac55a2346c5464492c537b917c53386e3c5330afec5321e52c4b22a74c4a27a40c42072cbc41c9f41c3d64b68c3b495f9c3aba13ac3a973c3c39c7124
  | 7, 22 => 0xd615db57d5fe0f03d5cab487d58069dad545c405d5221d85d517a3b0d4cc00b5d4b3a06fd43ee6d4d43b4710d40d082cd3e51f19d3cffe8dd3c5372bd3a5f1ecd3a5818ad39f0defd323907bd2c2c3f1d2866056d27663d3d260ad2ad24b9753d242b111d240b5b8d234c73cd202a09cd1eda8d4d19027c3d13bc578d0f9b3c2d0dc7e4fd0d19668d0942b99d0916c12d07c1c36d045cd86d0298d22d02833bad027d800d0100f4bd008803ecff89383cfe4943bcfcce651cfcc658bcfa4cb5dcf7de48fcf7c1695cf765337cf407144cf007eb0ce973472ce7c4248ce6fb730ce500fd2ce2a00c4ce26e691ce143b7dcded4e43cde4a846cd88a925cd679067
  | 7, 23 => 0xe02fe6a6e02ea024e01c9ac7dfc005fcdf92c7fddf281c36dedfcd84deb3bb0ddea88205de50faa1de096a95ddcc43a5ddb33bb8dda7b50cdd8dea65dd7b15e3dd6ea5dadd596074dd3d3700dd17d239dd008157dcc77d80dc9f5b07dc68b887dc198727dc14a0fedbef145fdbbe72bfdbb49797dba99926dae8fa02dad2c205dac952a4daa84752da89dfb6da75dd3cda053328d9ec8cf9d9e84218d9c529f5d9a9e3e8d969bdaed953ecf1d9521e35d8c02ba6d8b3a6c1d8aed5b3d8444f58d7f715ffd7f3cddbd7d4e6b9d7b888aed7a4dddfd7a0674dd79fc674d766be85d73642d7d72631afd6dbf9d0d6867c52d6751751d654ba97d633f60ad624b7eb
  | 7, 24 => 0xeab89a10ea4dbb54ea3b2c37ea2c7e8ae9d2a346e9b9662de98604ebe96eb876e8df9593e8b96856e87cd540e85a06bfe8555ecde83f0724e83bfeede8321083e828101ce7ff7344e7f9ecdfe7bf7392e788a9efe6af0601e63a5bb8e618b202e603d098e5d3c32de5abbc3ae5a6d58ae592816be550b524e53a925ee512fc49e4d7559fe4b3fc33e485ba91e461b612e441dd62e43165f4e4205b86e41fa70ce3e634bee3e10bace3d9d697e3d7eb34e3aa4360e3aa3950e329c42fe326e885e2fbba84e2e37376e2e25028e2a40986e29b2344e281ff11e20246cbe1e899f6e1dce7c6e182e072e10faff6e0c9e8ece0a6ace1e08e32fbe0860f6ce055e3d3
  | 7, 25 => 0xf2c866d9f2967310f2713c5bf264f621f25ab8fef2467e6df2426102f23e7812f1ee5b8bf1e4141cf1c9f7f6f1814993f180fe26f12f6228f0f5b7c2f0eb88a8f0c425b5f0bb5d0ff0b3f493f0b3b958f087dd1bf06eead0f03a8a7ff008d9a9efeb3a30ef998f0bef80ee1cef748482ef6f7f02ef2d702def03871eeefe3d26eefdf988eecbb1d5ee7b899dee764cdbee7470cdee0f2c2aee0badebedf84031edc55d3dedb4ffc6edb1d2a7edae57cded4a3ecaecd489f7ecc85af6ecb0f16ceca9b022eca30d89ec581153ec4c176cec1a55b1ec0c0acfebcbd59cebadf6cfeb95a307eb63acf4eb5bf8a1eb477ce2eb3c8130eae381f2ead19e9beace742a
  | 7, 26 => 0xfb5e3d05fb5e31effb48fb2efb44f4a7fb1b8d44fb160008fb0727effad40a08fabfd209faa06856fa824da3fa5e49b4fa157eacfa06cc4ff9946afaf960a7fbf9450ecff92d13fef905cab7f8e60afef8d54773f860be5ef85763bff838a23cf822de5cf804f0ecf7fd7f57f7f624edf7f4781ff7ae3510f76ec7a4f7454094f6ea807df6cd4f05f6bee892f6a6a6fdf6819ca5f6767b64f66c47fbf6331220f60933aef5ef30d3f5d72480f5c805f0f55cc17ef523895df4f61812f4dc82a0f4d1d519f4c72f4ef4b52652f494a606f48dc47df47c8197f46e1d1ff4628877f44badfaf41548bef3f85725f3f55c56f3e29ea7f3667e36f2f19ae5f2efe407
  | 7, 27 => 0xffe836c7ffa8cb86ff4ba005ff4083d6ff27f417ff206256ff0e5f39ff002d24fee102d9fec7887bfec11671feae58c2fe5ff6eafe25e3d0fd3cf676fd0886c5fcead502fcb2b799fc86c718fc792c06fc6db308fc67ec09fc5978d2fc16a82bfbf8e9a3fbc92630fba767a1
  | 8, 0 => 0x14e4c63814a557e0144d75e4143b447a13f2b34813e03d4013b0aa69137eadc713741cbf13525e1412afea601203cd3d12034bf411d6327b11a74fbc1134d98b10cf47f71088948f1081f41a107bd7e2105fae6e1046f544100673930f5b4b4d0e0fad290e0815b50dadfa5a0dac57240d4b7f020c995b070c6a0e1c0c5d09e50bfe0a830b8bc3500b66c6c60b0609310a1fa6d609de22d109c00ece09362f25092d7b59091c8009090539cd08acfdab084ce46407db97c8072f7f9a0706b2c4065071920636a78e05dedabf05c70dc804f8aa720449746d04372296039fa6b502c61e3b02073845019e54010163536b01203cb5011ae94c0067243900274461
  | 8, 1 => 0x2a134ad929cf964b2946da2728e43b1e28d33cda28c111d328501ec727e9a6bc27dc96a027b71d74279ef9052651630826404a90263c19f42617efd5261184d22603f20d25eb3ab625cf8ed225b8ea7e25050bbd24582c84242898c823d66c0122a83ace224fe79b22081eaf211ed878210bef7d20e76f1520d53b2f20d44a15209f67772073dbac1f1de2f31ebe6d631e8624621e4a28f41df557b81dedaf2f1d6cc1251d29cf891cf51ab41c92f1f71c21cf931b5837d81b23c1681ac0a6871a80a4a91a69146e19056fde188bc8eb183573b717beeb92179e925317842d801783eafc17483212168f19c11634e8be15ecdf7b15c9f8f41526407d151fd8b1
  | 8, 2 => 0x3f6bf1183f2aefa63eeef4383ea9d6383e95daab3e8e344a3e70b6583e110dca3db6d5af3d5b38783cc69ad73c72e43a3c47a3c83b6409d33b256fed3ab903833a5d6d8d3a292a32394fb8b4392c4c5d38b598033828b640379bce513758d8c136703f8936650291362d840b360b263135d682b23570ed58351f4ba534fd8f9434f2412834a6bbf3348ca9593415ef493380ffa7331bd8e23271372f326090e2316461b03158e5f730f8a76830ef0df92eeb9d9e2ecb0af82e8161812e5ad0f42de250752dc2dfc42da4c5112d9c2f0a2d8ab2772d85324f2d4e2c012d137bb42ca68d6a2c54b4db2c07c3d52b6276682b61d0852b1fd4852a56ef152a23fcd8
  | 8, 3 => 0x51fdb13b51b693ab5193eedc5169f3c25148bef550d3f8894fd860234f8361d94f67b15a4f47666b4ef8d9b44db846f84d5b0f1f4d2c78994d1f0d0a4c976bcf4c5619084bda97b44ba432784b7de2204a91f7fa4a80849f4a3e124249f6a9c149d14abc48c49ed048be4be24884a17c488161e448812873487a7262485d3356484a46c948262bfc47b97a1f479eb2bf4763d5124747e7a84729fcca4719203d467d24f34674aa7a462e36a1462a81b74553225e455186bb454ab35b451c491b451304ac44a1f912449bf73f43ce3f71431145a4428f55044210a9cf41dca50e41a5e610416b83fa41484fe74129e34b40fbaa5140bb7374404bf1993fb6052e
  | 8, 4 => 0x623d59bb61c4ca0961ba2ea661aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155fdbcaf95fbbd8765f42f66a5ee1b02f5ed814615ec0a0d45e7a70745e76f40d5e46c38d5e10b92b5df314645d7a22bc5d220a4f5d17af7e5cf92bd15cd9d4965ccd19515c09abb45be9bf4c5bd7019d5b104e755abc8ed05ab837c45a659f515a4f1bf45a3189ca599a7f12595bcad858afec955886daca587c4011582b812f56fbbfa656f6dacc56d70d6f56bc14ea566fec9355c416e9555817c9554b87375531749d54faa4b654c402305497707f5464510053580fea52f4ce4052d7e4e852c743405288adbf528823fa528778155259d3f65214412e
  | 8, 5 => 0x7432ac4a741e909d73fcdb2e73effae773d6544573c806ee739aba4d72f0848b7261ed797238ba20723112c271ed8a39711957f6709f29e0709007b3702538917014b70e6ffb47d66fefbffa6fe334a96f96aa0c6e9f6f316e6019a66e4858996ddf9bf86ddf391b6dd143dd6dc9ac696d7021b16d58edfc6d4e497e6ccba2d86c9dac1a6c6fb5386c53776b6b6945db6aad1ab569f7689d69a020e96990f250698745fb692341af68ef120d686b79bd6845dcd7679d2e7c6734e6cc66a00faf6633c4bb66337e2b65cf86ba65c297b665b7cff065a3f96a6589e6d06548fcf365141a55650d0185648b31c7640b0b2162f571bb62e4a8246256236e6252acaa
  | 8, 6 => 0x85096e7584c7ef0684a4eb0984554d618379858d836bd5b08335bccb8335077582ef922682bdd06b82912c53825ef9ea81a0fddb81825f16815e91d780f8674380a4cea98080963d80761e00805cdfa17faddb687f4e6f717edf79a77eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387caee35a7c64df8a7c35fc257bf5a68f7be224367b6994847b560a617b4f81ea7b34b1e67ae5581c7a915ed17a7d51517a4dbe1a7a4a86af7a00961c796de2c77947844078bbf1df789c2ad67824a817781bbe88781b5a2d777bd8b37761408c76f5200b7656ba3b763302ef7610422375d9148e75ae762f757c98e9757993917546e97a75091c44744b2fc6
  | 8, 7 => 0x99f3538199e605dd999d40fd99563c299953801d988a940b9856c76d980b978697c1956c97a08bf0977ecc11973ed5bb971d1063971b78fa971576b396bfd52d95ef1abf948b2054943c37c09422854893ef512a93bc1949936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e769193bfe8913ca0a890ca03d590bb5efa9016997d8ff294fe8fd5b8278f0d1f5a8f0439188e51afca8d7050208d0fc2b58cf9d90f8ca08ee28c2c63ac8bf9ac1f8bd5dd3d8b46ae338b313f378b1197d98a59084f8a31c07589bf6639890870db887fc3178836d176873e4523873abcfc873a7812869920c38679d8ee866762fa863e8dca8612f9bc852a6cca8517eb87
  | 8, 8 => 0xacade3f4ac88f15aac857047abdc3790aba938e9aba72f48ab8d39dcab5143c1aaab0016aa2928b5a9fe99aea9dcb0daa8836763a87d0737a81a4110a7c9a9c0a7b45779a787170ba7451c10a6cad64ca69ea38aa6132c8fa5979a20a53e5d47a45d8df3a4219285a2dc573ea2856c09a2816e63a22ad984a2123d2ba1f93924a1817081a1227608a0cdf1f5a0996627a0580e3aa01ea3699fdffdca9f9d36f59f665d639ec3ced29e80c2f39e7fde839e6b37349e57715f9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d1ccf2c9c8471599c702a6a9c5450049b2729919af4a6149ac5a49b9abe4f199a74c3bf9a24df759a1ae87b
  | 8, 9 => 0xc29e68eec24a4dcbc22f99e2c2054b3fc1c7c6d9c1162fb5c0ded9e4c0acaabbc01f313fbffa6377bf258e37be9151c1bdbc371ebdadf2e6bd29a123bceb6dddbcb08eaabca76cc7bc61b383bc493651baf6b536ba7e2584ba6412eaba09eb20b9b6b765b94a71c2b8a6039ab873dd03b7f3667ab7304f88b6e81122b6b9fdb8b6b87180b6ad522db655f301b55cf615b4e46663b4ca53c9b4c678f3b3a73663b38bd90ab38388a0b36f1e86b3491b5db3294770b2eae545b2de2e72b2aee19fb270e6dfb1e4d48fb1b9b89cb1a8d921b1969067b1835a13b12b8a76b0ba412eaf29480eae97cbcaae42d19aae13f666adeac070adb40031ad512624acd12ef0
  | 8, 10 => 0xd3c2bc15d395ba5ad382f9b6d3770f2dd303e22ad2ef3c3dd220727dd2093797d1d1994cd1bae1c4d1866965d134612bd0a04b2cd08ef8b3d05e2ec6cfe6e6c3cfa4cb5dcf7e006acf304b41cf2a06eacee4c0d7cecdbb2dce2f4783ce21b05acdfdc547cd6a2309cd1d64afcd1adb1fccb1442eccaea0ebcc905a49cc498e70cc48fdc4cb9ed109caea6e3dcaa8a944ca6f605dc9d64155c9b8ff51c9a9074bc95ae30ec93813c2c92832a7c8ca003fc88e04d1c887f139c8281008c8056c20c78ef939c74fc98cc712a95cc705df31c6baaf4ac665ab70c61b6dcdc5d12534c5c05a0ac5af4d4cc550af1cc4fea445c4c3a943c3c94e1ec397ce49c2b7086f
  | 8, 11 => 0xe4ee52bee48b24f7e4491768e3e7eb29e3db6be9e2699555e1580fdde11b01c6e1063b85e08b28c6e0197569dffc3c88dff6d8e6dfdbee33df7e4a35df6f721cdf6958f2df632782df333469df3041e7df281c36deea97d0ded08536de8fe568dd999779dd836026dd2676c2dcdb46dbdcae7700dc73032bdba8f6f6db9cc1d4db34880bdb22e5a3db1011a3da67937eda3bba91da117184d9997548d980a4dad92f797bd90dbaecd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d72c1efbd7202886d64c5e49d6324223d5a17579d56e1b5dd54dbb4ed513ef94d4f48d21d4a2d4acd4a1fb70d4950c5cd46d5c29d4555e61d3e96be5d3dcceaf
  | 8, 12 => 0xf98415fcf9652d57f891dd94f855826cf8213c27f7e6fda7f7c4f1aef7705476f6e3b16bf6d70d67f5fca222f5d284e5f589f083f50052a3f4e5aef1f43ab31cf412b20ef39a63bcf2d80fa1f2becd6af2b86089f28e22a6f2301733f1551f9cf0e506c5f0ca0198f07ed1b1f062e301f00a7f76efd70c9eefced22eefa22a00ef8f5aa1ef56e089ef463ff4eef0d408eeddb2bbee9ef714ee43f5cfedc22ff3ed560f72ed4cb68cec628b55eb9a0147eb6e52dfeb693e5bea35130de8d515bce8a0331ee8083267e7ab06f8e7a23e5ee7919837e6c9add1e6b6c017e60659a2e6004226e5b3348ae59728e6e591dc4ae548998ee5443967e5439b84e4fa4eb6
  | 8, 13 => 0xff87ae4aff27f417ff1600c5ff11ddb5fea82cddfe1aa226fdcbb131fdae81a5fcfd74c7fc481500fbd7cab9fbb7c077fbb254fcfba678c4fb8c9ad2fac7f7bafab63cc8fa615c89fa3b72c5f9ebca26
  | 9, 0 => 0xfbec77adfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7faaa179779a71f529c904481bd867a875885e9baae7f7890767be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffff00000000000000000000ffffff00ffff0000ff00ff0000000000f0f0f0f000000000f0f0f0f000000000ccccccccccccccccccccccccccccccccffffffffaaaaaaaa0000000000000000
  | 0, 1 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff000000000000000000000000ffccffccccccccccff00ff0000000000ffff0000ffff0000ffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000ffffffffeeeeeeee0000000000000000
  | 0, 2 => 0xfffff0f0ffff00000000000000000000ffffffffffff0000ffffffff00000000ffffff00ffffff00ff00ff00ff00ff00ffc0ffc000000000ffc0ffc000000000f000f000f000f000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffff0000eeee0000ffff0000eeee0000ffffffffffffffff0000000000000000
  | 0, 3 => 0xeeee0000eeee0000eeee0000eeee0000ffffffffeeee00000000000000000000ffff0000aaaa0000ffff0000aaaa0000ff00ff0000000000ff00ff0000000000ffffffffffff00000000000000000000fffff0f0ffff0000f0f0f0f000000000ffffff00aaaaaa00ff00ff00aa00aa00ff00ff00ff00ff00f000f00000000000
  | 0, 4 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333333333333333333333333333ffccffcccccccccc000000000000000000000000ffffffffffffffffffffffffcccccccccccc0000cccccccccccc0000ffffffffaaaaaaaaffffffffaaaaaaaaffffffcc00000000ffffffcc00000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f000f00000000000ffff0000ffff00000000000000000000ffffff0000000000ff00ff0000000000ffffffccffffffcc0000000000000000fffff0f000000000f0f0f0f000000000ffccffccccccccccffccffcccccccccc000000ff0000ffff00ff00ffffffffffffffcccceeeeccccffffcccceeeecccc
  | 0, 6 => 0xffffffcceeeeeecc0000000000000000cccccccccccccccc0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffccffcc00000000ffccffcc00000000ffffffff00000000ff00ff00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffc0c0ffffc0c00000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 7 => 0xffffffff00000000ffff000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00aaaaaaaaff00ff00aaaaaaaa00000000ffffffff00000000ffffffffffffcccc00000000ffffcccc00000000
  | 0, 8 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffff0000000000ffffff00000000000000000055555555ffffffffffffffff00ff00ffffffffff00ff00ffffffffffffffff00ffffff000000000000000000ffffccccffffccccffffccccffffcccc00ff00ff00ff00ff00ff00ff00ff00ffcc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 9 => 0xffffffffeeeeeeeecccccccccccccccc0000ffff0000ffffffffffffffffffffffffffffffffaaaa0000000000000000ffffff00ffff0000ffffff00ffff0000cccccccc88888888cccccccc88888888ffeeffeeeeeeeeeeffeeffeeeeeeeeeef0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0c0f0c0f0c0f000f000f000f000
  | 0, 10 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffff0f0f0f000000000000000000000000000000000fffffffffffffffffff0fff0fff0fff0000000000000000011111111111111111111111111111111ff00ff0000ff00ffff00ff0000ff00fff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffff00000000f000f00000000000
  | 0, 11 => 0x3333000033330000333300003333ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeee0000000000000000ffffffffeeee0000ffffffffeeee0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff00ff00ff00f000f000f000f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffff00000000f0f0f0f000000000
  | 0, 12 => 0xffffcccceeeeccccffff0000aaaa00000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000fffffffff0f0ffff0000fffff0f0ffff0000fffffffffffffffff000f00000000000ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 13 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000fffff0f0aaaaa0a0f0f0f0f0a0a0a0a00000000011111111ffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffccffffffccffffffccffffffccffffccccffffccccffff0000ffff0000eeee0000eeee0000aaaa0000aaaa000000ff00ffaaaaaaaa00ff00ffaaaaaaaa
  | 0, 14 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffff00ffffff00ffffff00ffffff00eeeecccceeeeccccffffccccffffcccc0000ffff0000ffff0000ffff0000fffffffff0f0fffff0f00000000000000000fafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffeeeeeeeeffffffff00000000ff00ff00ff00ff000000000000000000ffffffffffff0000ffffffffffff0000ffccffcc00000000ff00ff0000000000fffffff0fffffff00000000000000000eeeeeeeeeeeeeeeeffffffffffffffffc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0
  | 1, 0 => 0xffffffffffffffffff00ff00ff00ff00ffccffccffccffccffccffccffccffccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffff0000ffff0000ff000000000000003333333333333333ffffffffffffffffffff0000ffff0000ffff0000aaaa0000ff00ff00ff000000ff00ff0000000000ffffccccffffcccc0000000000000000
  | 1, 1 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccccccccccccccccccccccc88888888f0f0f0f0f000f000f0f0f0f0f000f000fff0fff000000000f0f0f0f000000000ffccffccffccffcc0000000000000000ffffffffaaaaaaaacccccccc88888888fff0fff000000000fff0fff0000000000f0f0f0faaaaaaaa0f0f0f0faaaaaaaa
  | 1, 2 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0c0f0c0f000f000f0c0f0c0f000f000ccccccccccccccccfffffffffffffffff0f0f0f055555555f0f0f0f055555555f0f0f0f0f0f00000f0f0f0f000000000ffffffffff00ff000000000000000000cccc3333cccc3333cccc3333cccc3333
  | 1, 3 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f000003333111133330000333311113333ffffffffaaaaaaaaffff0000aaaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffffffffffffffff0f0f0f000000000f0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaacccccccccccc8888cccccccccccc88880f0f0f0fffffffff0f0f0f0fffffffff
  | 1, 4 => 0xcccccccccccccccc3333333333333333ffffffffccccccccffffffff00000000ff00ff0055555555ff00ff0055555555ffffffcceeeeeeccffffffcceeeeeeccffffcccceeeecccc0000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffccccccccccccffffcccccccccccceeeecccceeee0000eeeecccceeee0000
  | 1, 5 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffccccccccffffffffccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff00ff0000ff00ff00ff00ff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fccccccccffffffffccccccccffffffff00000000eeeeeeee00000000eeeeeeee0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 1, 6 => 0xcccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff0000eeee00000000000000000000ff00ff00ee00ee00ff00ff00ee00ee00ffff0000ffff0000f0f0000000000000ff00ff00f000f000ff00ff00f000f000cccccccc33333333cccccccc33333333ffff0000ffff0000ff000000ff000000
  | 1, 7 => 0xff0000ffff0000ffff0000ffff0000fffefecccceeeeccccfefecccceeeeccccffffffff0000000000000000ffffffffffffff00ffff0000ff00ff00ff000000ffffffffeeeeaaaa0000000000000000ffffc0c0ffff0000ffffc0c0ffff0000ffffccccffff0000ffffccccffff0000ffff0000eeee0000ffff0000aaaa0000
  | 1, 8 => 0xeeeec0c0eeeec0c0eeeec0c0eeeec0c0eeeecccceeeecccceeee0000eeee0000fffffff000000000f0f0f0f000000000fffffff000000000fffffff000000000ffffccccaaaa8888ffffccccaaaa8888cccc0000cccc0000cccc0000cccc0000ffffffffffffffffff00ff000000000033333333333333330000000000000000
  | 1, 9 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000f0c0f0c000000000f0c0f0c00000000000000000555555550000000055555555
  | 1, 10 => 0xaaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa0000000000000000fcfcfcfcccccccccfcfcfcfcccccccccc0c0c0c000000000c0c0c0c000000000cccccccccccccccccc00cc00cc00cc00cfcfcfcfcccccccccfcfcfcfccccccccff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0ffffffff
  | 1, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fafaaaaaaaaaaaaafafaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0aaaaffffaaaaffffaaaaffffaaaaffff000000ff0000ffff000000ff0000ffffffffffffeeeeeeeeffffffffaaaaaaaa0f0f0f0f0f0fffff0f0f0f0f0f0fffffffff0000ffff0000fffff0f0fffff0f0
  | 1, 12 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000ff00ff00fa00fa00ff00ff00fa00fa00fffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffeeeeffffeeeeffffeeeeffffeeeeeeeeeeeeaaaaaaaa0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0000000000000ffffffffffffffffffff
  | 1, 13 => 0xf0f0f0f000000000f0f0f0f000000000000ffff0000ffff0000000000000000ccccccccccccccccccccccccffffffff0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5feaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0000cccc0000cccc0000cccc0000ccccccccccccccccccccffffffffcccccccc33333333333300003333333333330000
  | 1, 14 => 0xaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f000000f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffccffccffccffccff00ff00ff00ff000f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000cc00cc00cc00cc00cc00cc00cc00cc00
  | 1, 15 => 0xffffffff0000000000000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ff000000ff000000ff000000ff000000ffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff000000000000ffff
  | 2, 0 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffffff0f00000fffffffff0f00000ffffeeeeeeeeeeeeffffeeeeeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 1 => 0xfafafafaeaeaeaeafafafafaeaeaeaeaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000ff00ff0000000000ff00ff00000000eeeeeeeeeeeeeeeeee00ee00ee00ee00ccccccccccccccccc0c0c0c0c0c0c0c0fffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaafefefefeeeeeeeeefefefefeeeeeeeee
  | 2, 2 => 0xaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffff00ff00ffffffffff00ff00ffffffff00000000ffffff0000000000ffff0f0fffff0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffccffccffccffcccccccccccccccccc
  | 2, 3 => 0xf0f00000f0f0f0f0f0f0f0f0f0f0505050555555555050505055555555533333030333330303333303033333030faaafaaaaaaaaaaafaaafaaaaaaaaaaaffffffffeeaaeeaaffffffffeeaaeeaaf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0eeeeee00eeeeee00eeeeee00eeeeee00
  | 2, 4 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaffff0000ffff0000eeee0000eeee0000f0f0f0f0c0c0c0c0f0f0f0f00000000011111111111111115555555555555555ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffffffcccc0000ffffffffcccc0000
  | 2, 5 => 0xfafa0000aaaa0000fafa0000aaaa0000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcff00ff00cc00cc00ff00ff00000000003333333322222222333333332222222230303030303030303030303030303030eeeeeeee00000000eeeeeeee00000000aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 6 => 0xeeeeeeeeeeee0000eeeeeeeeeeee0000cccccccccccccccccccc0000cccc0000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffff11111111ffffffff111111110f0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaa03030303030303030303030303030303
  | 2, 7 => 0xf0f0f0f0f000f000f0f0f0f000000000ee00ee00ee00ee00ee00ee00ee00ee00eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0000cccc0000cccc0000cccccccccccc0000cccccccc00000000f0f0f0f0f0000000f0f0f0f0f0000000aaaaffffaaaaffff0000000000000000
  | 2, 8 => 0xffffccccffffccccccccccccccccccccf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffffffffccccccccccccccccfffffff0fffffff0fffffff0fffffff0cccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 9 => 0xffffff00aaaaaa00ffffff00aaaaaa0000000000111111110000000011111111fff0fff0ff00ff00f0f0f0f000000000ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaacccccccccccccccccc00cc000000000000000000555555555555555555555555
  | 2, 10 => 0xf0f0f0f0c000c000f0f0f0f0c000c000aaaaaaaaaaaaaaaaffffaaaaffffaaaaff00ff00ffccffccff00ff00ffccffccffccffcceecceeccffccffcceecceecceeeeeeeeeeeeeeeeeeee0000eeee0000f0f0f0f000000000f000f00000000000aaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 2, 11 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaffff0000ffff0000ffffff00ffffff0000ff00ff55ff55ff00ff00ff55ff55ff00000000000000003333333333333333fff0fff0ff00ff00fff0fff0ff00ff00ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0000f000f000f000f0f0f0f0f0f0f0f0ff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
  | 2, 12 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaaffffcccccccccccc000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffffffff00000000ffccffcc00000000ffff0000ffff0000ffffccccffffccccffffffffcccccccc0000000000000000ff00ffff0000ffffff00ffff0000ffff
  | 2, 13 => 0xcccccccccccccccc00000000ccccccccf000f00000000000f000f00000000000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3000000ff000000ff00ff00ff00ff00ff
  | 2, 14 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 2, 15 => 0x33003333333333003300333333333300003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaa1111111155555555111111115555555533333333333333333333000033330000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 3, 0 => 0xff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ff00ff00fff0fff0ff00ff00fff0fff0fffffffffffffffff000f000f000f000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 3, 1 => 0xffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffcccccccccc00000000ffffffff0f0f0f0fffffffffffff0000ffff00000f0f00000f0f0000ff00ff00ff55ff55ff00ff00ff55ff55
  | 3, 2 => 0xffff0000ffff0000ffff3333ffff3333f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0f0f0f0f000f000f0f0f0f0f000f00eeeeeeeeeeeeeeeeeeeeeeee00000000ccccccccddddddddccccccccddddddddf0f0f0f0fffff0f0f0f0f0f0fffff0f0ff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff0fffffff0f0f0f0f0f0f0f0f0
  | 3, 3 => 0xf0f0000000000000f0f0000000000000fcccfcccfcccfcccfcccfcccfcccfccc0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000000000000f0f0f0f000000000f0f0f0f
  | 3, 4 => 0x3300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00fefefefefefefefefefefefefefefefee0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ff00ff00ffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0fff0fff0fff0fffaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 3, 5 => 0xffccffccff00ff00ffccffccff00ff00aaaafafaaaaafafaaaaafafaaaaafafaffffffffffffffff00000000fffffffffefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0
  | 3, 6 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffccccccccccccffff000000000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffffff0000ffff0000ffff0000f0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000
  | 3, 7 => 0xccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa0000ffff0000ffff0000f0f00000f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaa33333333000000003333333300000000
  | 3, 8 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffff00000000ffffffff00ff00ffcccccccccccccccccfcfcfcfcfcfcfcfffccccccffccccccffccccccffccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee00ff00ff00aa00aa00ff00ff00aa00aaccccccccccccccccc0c0c0c000000000
  | 3, 9 => 0xffffffffeaeaeaeaffffffffeaeaeaeafcccfcccccccccccfcccfcccccccccccfffffffffafafafafffffffffafafafa1111111111111111fffffffffffffffff0f0f0f0000000000000000000000000eaeaeaeaeaeaeaea0000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ff00ff0000000000f000f00000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffff
  | 3, 11 => 0x15151515151515151515151515151515ff00ff00ff00ff00ff0fff0fff0fff0ffcfcccccccccccccfcfcccccccccccccc0c0c0c0ccccccccc0c0c0c0ccccccccffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000
  | 3, 12 => 0xccccccccccccffffccccccccccccffffff33ff3333333333ff33ff3333333333f0f0f0f0c0c00000f0f0f0f0c0c00000ffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000000cccccccc00000000
  | 3, 13 => 0x33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff0000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff0000000000ff00ff00ff00ff00f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 3, 14 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0fffff000ffff0000fffff000ffff0000fffff0f000000000fffff0f000000000000000003333333300000000333333330000000000000000cccccccccccccccc00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffffeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
  | 3, 15 => 0xff0fff00ff0fff00ff0fff00ff0fff00eeeee0e0eeeee0e0eeeee0e0eeeee0e0ffff0000ffff000000000000ffff000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff000f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 4, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c00000ffff0000ffff0000cccc0000ccccffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaacccccccccccc000000000000000000000000ffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff00000000
  | 4, 1 => 0xfcfcccccfcfcccccfcfcccccfcfcccccff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffcccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000ff00ff00ff33ff33ff00ff00ff33ff33ff00ff00ff00aa00ff00ff00ff00aa00ff00ff000f000f00ff00ff000f000f00
  | 4, 2 => 0xffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00ffeeffeeffeeffeeffeeffeeffeeffeeccccc0c0cccc0000ccccc0c0cccc0000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 4, 3 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ff00ff00f000f000f000f0ffff00ffffff00ff00ff00ff00ff00ffaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 4, 4 => 0xff00ff00ff00ff0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc
  | 4, 5 => 0xffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 4, 6 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0
  | 4, 7 => 0xffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fcfcfcfc00000000fcfcfcfc00000000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc00f000f000f000f000f000f000f000f0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000
  | 4, 8 => 0xffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc
  | 4, 9 => 0xfffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 4, 10 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff0033003300330033003300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x210800a07c1050000c070020040850000c0700a0041e50001d0700a0041b500015068010140e500003028010140e5000160640a0041050000700c0a00400501c0c06001014176000160540a00400501c0c050130481060001102c0a0241050000303c010140e5000070340a0140450000c02c0a0240850000701801014045
  | 5, 0, 1 => 0x30ac010141050002a00c0a0140e50000a004050a40e5000280301c0081050002700c0a0040e5000110700a02410500003028050980e50000700c0a0142550000c0700a0240850002400c0a00405500003008010140e50000c080020041e50001d080020041b50001d0700a08c1050002200c0a0040e50001107002004105
  | 5, 0, 2 => 0x110d0200281050000c0700200036500003028010d40e50000c0d020028085000330280101404500003004050c80e50002d0680101410501c200281f04031600003028120040e500007044200c010500007030200c0085000070bc010140450001c008010002e50002d028010141b5000070800a07c2c50002200c02004105
  | 5, 0, 3 => 0x380700a07c10500007030200283750000302805038365
  | 6, 0, 0 => 0xa004051100e0b98000303302801014436000070541a0040504180001c1d0800a08c106000071080c0800a02180001c03028010141060001c028050382e0d980001c2003c010002e6000070440a0044104180001c0c0284001410603020008010140e05dc000fc20008010142e60003e0f40a004050398000f03b028010141b60000c0e80a0043904180001c110800a098106
  | 6, 0, 1 => 0x703020144120418000800a140010142e600007030200284f0d9800138070800a0040060000c00c0a0040503980001c1d0800a0044d6000221301c0080104180001c0c0800a12c08600007030190280104180001c0c1281c124106000070a00c0700a04180001c0c0804811c106000460800a0040506d80008002048010382e60000703020028120b18001140703020028366
  | 6, 0, 2 => 0x71081c0281f0418001700c08002004106000070805b004000b980005820028010002e6000070305a164050418000301c0ac010141060000c080580485704180008002004350382e60002000801014560b9800154070442002801600007044200284b04180001c13004050b854600007030200c05304180003052028010141060002205815028010418000302002839000366
  | 6, 0, 3 => 0x20028580142e0d980001c0c018010144360000000c0a004050394000b40a004050382e600007044200285704180001c200281f17c106000070442002809041800080020140e0b83660005e0301c028090418000880700c0a0041060000703020028570218000700f004050382e600007030200c01204180003020008010385d60003c0700a0040506d80001c0c0800a024086
  | 6, 0, 4 => 0x6c0301c0080104180001c6b0800a07c106000070700a004000b98000801a004050382e600007044600280104180001c6a0800a1a4106000070300a0046804180001c0c19c200281060000c080010146604180008058194010146460004e0700a0040503980001c2803020008106000070800a0040518d807030200281204031701c620302018401015c0001c0c1800a004086
  | 6, 0, 5 => 0x700c0a0142604180001c0c1680101472600007030200043202180008071008010382e60003c080020040506d80001c420800207c106000070302016c000d9800030201c0010141060000700c020040504180001c280300a104106000220301c1bc0104180001c200280501036600007030201b80104180001c0c07030048106000070800a004080b98001b40703020028016
  | 6, 0, 6 => 0x33028010142e1f58001f01d0700a004106000380301c02812041800154070a00c0800a6000071080a07c41041807030201ec0a0481070000703013004051e98001e407030201e0106000070300b028010218001dc0c0800a00405600007044200043204180001c0c1d80101410601c750300218401015c00154071d00c0800a6000070800a0047302180001c2700c0a004106
  | 6, 0, 7 => 0x8301c0c0800a00180001c820800a0040060000c0741c0080104180001c0c0800a02036600081028010140e0b980001c2a00c0a014106000070301c028000d98000881c028010382e600007028010142904180001c200281f0408060000708002004000b98000807f004050382e6000070440b0280104180001c1c028050103660007e030200280103980013820008010140e6
  | 6, 0, 8 => 0x7030200288a0d980001c110800a0403660005501c420800a07d80001c20028050b8256000071a8200281f04180001c20028260002e6000220308904c0104180001c5a004050b86460003d028010140e0b980001c0c080012201060000721c0a004050118001540700c0a00405600007030860800a02180001c0c08085004086000220301c0082604180007084028010140e6
  | 6, 0, 9 => 0x70a00c1800a04180004420028010e410600007030300484104180001c2002890014106000070308f04c1204180017807030200c010600007030200288e00180001c11218200281060000704420214010418000880c0708d00410600022030202300104180003020028010e40860003c0806f0040506d807030140800a0481070000702801104000b980001c20028120b88b6
  | 6, 0, 10 => 0x200ac010140e0b98000901c028010142e6000160b40a004050418000580c0800a004006000550880c0700200580025007030200285d60001c008010140e0b980001c0c080480481060007c074200080104180001c0c0809300410600007018010142e1f580008092004050382e60000c08058164050418000700a004052442e6000220302a070020418000b402004050402e6
  | 6, 0, 11 => 0xc0809a0043904180009c1c028010382e60001c028050980e0b980001c1d0800a26410601c0c0501300405041c001780c0d0200281060005501c0c080300498000880c070012601060000703020008000d98000700a0040503804600022080020040e0b980001c1c028050b8256000070809700405041800258200280101410600007030202541204180001c0c08078048106
  | 6, 0, 12 => 0x70302016c0102180001c0302812004106000a10301c0080504180001c0c0800a2801060002a0700a0140e0b980001c2027c050b83660000c0801a0040503980001c0c0800a27810600021030200281204180001c9d0800a0042e6000070300a104000d980001c4c0bc01014106000070a00c0803204180001c0c0803027010601c0c0809b0040505dc0001c15028010002e6
  | 6, 0, 13 => 0x1c620301800405041ca601c0c0804801410700007030a50280104180001c0c0803011c106000072900c0800a04180001c0c0800a040a3600007030202880504180001c03004050c810600007044200280102180001c60028010002e600003028010140e0b98000301c008010d4106000070e0200281f04180001c0c0803007c106000070640a004100b980001c0c0800a004086
  | 6, 0, 14 => 0x70300a004052b1800030201600101472601c0c08002014430d9c0001c0c080122ac1060002000c0a004050398000881c008010402e6000070305a0485704180003020028aa2a41060001c0ac01014100b980001c0c080a8004056000070f8200280100180001c0c0800a014a76000071082007c3204180009020008010142e60004c0cc0a0040504180001c110805b004106
  | 6, 0, 15 => 0x700c0a014100d98000880c2c802004106000070301c0280102180003020028b10141060007915407030201e18000ccb0028010147d600028030200283904180001c0c080af004086000ae03020028090218a6030201ec0a0141070000708030048100b980000801014410382e60005e0300b0280904180001cad0800a07c10600020008050980e0b98070800a07c01040437
  | 6, 1, 0 => 0x30700a0040503980001c651680101464600003028010143904180001c0c08001014b66000070800a004082d580001c0c2d00a0040860000703020124120418000881c008011cc106000070441c0280104180001c0a168050b8366000220301c0280106d800080022cc010140e600007080010c8000b980001c0c0809a00410600007044202bc010418002b8110800a024106
  | 6, 1, 1 => 0x70806e004100b98001f02d02801014106000072f00a0040504180001c0c0800a004bb600007130060040504180001cba08002048106000072e4200281f04180001c0c080300405d60000703060028000d98000f81c028010140e600007044b402801041800108200281f0e410600020160010142e19180001c200c0121cc106000072e020028100d980001c0c0800a2dc006
  | 6, 1, 2 => 0x70540a0040506d80001c0c0800a0041e60001c028120040e0b980001c4c0340a01410601c0c0807b02847041c000301c0080104000600007030202f802041800114070800a0042e6000070800a0002e0d9807030201601215c10700007074200280106d80005402004050382e6000220301c008100d98000302002801014bd600020004052600e0b98000fc1c028010142e6
  | 6, 1, 3 => 0x5e0301c008010418000800a004390002e60000730c20028c2041800130c1028010140e600007030200080102180007001014320382e6000073040a0040501180001c0c0800a174c0601c0c0800a15c10021c0001c0c070490481060000700c0f0040504180005815028010140e60000c0b402004050418000880c00801110106000072c006004051f580001cbf02801014106
  | 6, 1, 4 => 0x22130200080104180001c0c0800a31c106000070304a0804904180015407030201e01260003e0807f0040503980001c0c0800a31810600003028010141003980001c1108002004106000070a00c0805b041800030200c0120e410600022030200080106d8000880c0700a08c1060001c028010d40e0b980001c0c080320003660000c080c5004050418003100c04c01014106
  | 6, 1, 5 => 0xc0700a0040e1758000f820008010140e600007030203241204180001c0c02801104086000220303b008010418001700c0700a0041060000c07002004c804180001c200287300036600007030200282602180001c03028010140e6
  | 7, 0, 0 => 0x2201c2003c010402e700007030201e0010141070000c0285a004050e4107000070300a2dc05104107000ce088070800a004107000070800a19412004107000220800a004730e41070000703020028cd004107000ae0e00c0800a01410700007080b002812004107000070800a330011cc1070000708002014100b83670000713020004050c81070005e01c0c080010c8107000070302032c05098647000ca0f820028010140e7
  | 7, 0, 1 => 0x703020354d40141070009415407030200281270002201c0c0a81c028107000550302002858004057000070b40a004050402e70000703020028010002e70002201c0c0800a34c1070000c08033028050403670000703020348050c810700007030d1340010141070000703020028120040870000703087004050c87d7000070800a004051cc1b70000703012004321041070000703020254010141070002201ccf0800a0042e7
  | 7, 0, 2 => 0x703086080300481070005501c0c0800a004dc7000070800a0040536c107000da01c0c0800a00410700007030200040536410700007030340800a0481070000001c03028010141060000736020028010141070005501c0c35c20028017000070302002801040d6700007030cb00405104647000070800a048261cc10700007030270800a09810701c0c0800a16012004108000070303b004050c8107000070302001432040c07
  | 7, 0, 3 => 0x703020384120041070000708065004050c810700007030200281f0241070000c08001014980400e7000070301c0285901410700007080b0004050c81070000c3441c02801014107000e001c0c0800a0040570005e01c20028011cc1070005501c0c0803000405700007030df04c050981070001c02801014100382e70000703020028260405d70000c0fc1c02801014107000070302037802004107000dd08002004050402e7
  | 7, 0, 4 => 0x703020028053a0107000070302039c0101410700007030200281f15c1070005e01c0c02c0a0041070002201c0c3980a004107000070302003c05040367000070302a080020141070000001c420800a07c1060000721c0a004051cc7d70000702812004411cc1070005501c20028120042e7000073940c0800a004107000070800a390051cc1070005501c0c0807f0040570000738c200281f004107000070302002801040e27
  | 7, 0, 5 => 0x2201c0c080013b0107000070300a01444040367000070700a004050382e7000070302001812004107000070800a3ac010402e7000070800a048733a8107000ce154070800a014367000ae01c0c0800a0040870000708005098321cc107000e901c0c0800a014107000070ec0a004051cc107000070800a01473040c07000070300a004410405d70007c01c1d0800a004107000070e00c0800a048107000941540703020014327
  | 7, 0, 6 => 0xf201c0c080cb004057000070a00c0800a004107000f10302000801014107000072180a3c0050402e7000070800a370730403670000c08001014983bc1070002000801014390402e70000703020008120403670004e01c1c0280101410700007030201c40a04036700055088070301c028017000070800a00405040ee70000703020028ed0141070002002802004050382e7000070442002812004107000070302000432320107
  | 7, 0, 7 => 0x70800a00473320107000070801a004050402e70009401c0c0800a014367000070308608002048107000071080c080120c810700094154070800a0147370000703020004053d01070005501c6c030200280170007c01c15028010141070004501c0c0800a0041070000c0700a0143904036700007004050c8411cc10700007030f30800a0481070002201c0c0800a1641070005501c20004050c82e7000070302002810000367
  | 7, 0, 8 => 0x553e8070800a00405700007080af004050402e70004e088070800a004107000ae0800a024050402e7000070301c00805098107000ae01c110800a00410700007080f915c051cc1070002201c20028010382e70002201c0c1805b0041070000702805104100b8367000070302002801014f870000c0700a048010400e7000ca030201fc010140e7000dd0302000812004107000943dc5501c0c0800a7000073d8203d459014107
  | 7, 0, 9 => 0x710820028121cc1070008303020028050e41070002203020028390403670002201c0c080fe0041070005501c0c0f40a004057000070308904c01014107000f7154070800a0042e7000070800a08c050402e70000c0800f004050e4107000070540a048010402e7000070301c0280114c10700007030203f405040c07000070302707002004107000071d4fc028120041070009401c0c0700a014107000fb1540c08002004057
  | 7, 0, 10 => 0x71301c028120041070000708001014ef0402e70010303020008010141070000c08002048010e4107000071080c0800a0405d70000c07001014320400e70000c08071028010e410700007030200280506c36700007408a103020028107000070302004c590141070000703020004054041070000708006004051cc1070000c02801014440e4107000070800a005001cc1070000c0800200405040ff7000ce1542002801014397
  | 7, 0, 11 => 0x7030204140101410701c0c0800a04801040438000071d4fc004050c81070000c0800a004390400070005501c0c080120043270002002805098390402e7000070302000405260107000210302002801014107000070301d080020041070005501c0c0800a2dc05700007030200284f0041070000703020028690403670002002801370730e4107000070302000904004107000070800201473040367000070302000861004057
  | 7, 0, 12 => 0x70800a048090402e700007030203ac010c8107000070800a42c050402e7000070301c234010141070007c0880c080020041070000703020028010150a70009408807030200281070000703020230010141070000713020028050403670005e01c0c0800a04036700007031090800a00410700007030204200a004107000070302041c05418107000ca03020008010140e70000705401014320402e70002201c0c08002098107
  | 7, 0, 13 => 0x7030863c0050c8107000070302043c0a0041070002201c0c0810e004107000071301c004050c81070001c02801014730400e7000243280c0800a0040570000a00405104390402e70000703015008010141070000703087028051f4367000070300a0484104036700022030d1028010e4107000dd08002004051cc107000072b40c0800a04810700007030203f40101410700007028010150d0402e700007030200290c004107
  | 7, 0, 14 => 0x5e01c0c218200281070005501c2002812004737000000880c070020041060005501c0c09c200280170002201c2016c010402e70000c0700a004350400e70002201c0c081110041070005e01c0c08085004107000ca0303d028010140e700007030202bc12004107000070303b028050403670000c0800a11c390403670002205820028010402e70002201c0c00801104107000070800a048570402e7000070302002812440107
  | 7, 0, 15 => 0x7c0f020028010141b70000c0800a004050e41b7000070700a0040536c1070000001c20028010002e6000070800a19405040367000ca03020028b70140e7000070800a3ac011cc10700007080b00280504036700007030860281210410700007030270700a0981070005501c0c37c130040570011303020028010141070000c0800a330010e41070005501c0c0800a0045d700007030201bc05098107000070302000405448107
  | 7, 1, 0 => 0x5501c20004050c87370000c0800a048260e4107001140700a004050402e7000070306f00405104107000ae03020024050c81070000703020270010c81070000733c20008010142e70000c070d0004050e4107000072180a3c0051cc107000ce01c20008010141070002000801014730e410700007108200281f00410700007030200281241c1070002201c0c0808d00410700007030050c8410403670000703020048013bc107
  | 7, 1, 1 => 0xca03020028050980e70000703020029180041070002201c0c0800a2641070004c0800a004050e4107000070302045c0a0041070005e03020028010e4107000f715407030200043270000708071008010402e7000070302008c050c81070002201c0c0800a000367000070302a070020141070011601c0c0800a004107000070301d0800a0981070000703020008d30141070000703020028c8040367000070302045401014107
  | 7, 1, 2 => 0xc0800a01439040c07000ae0800a024051cc107000070301d028011041070000703020470020041070000702805104730403670000c21c0a004050e47d70000c02812004410e41070005501c20028050b8367000070800a004470402e7000070700a00405040ee70011b01c0c0800a0041070000001c0c08030048106001140301c234010141070011a01c0c08119004057000070300a048014341070000c0700a004050382e7
  | 7, 1, 3 => 0x202c00a004050e4107000ae0300b02809014107000070302042c050c8107000f7154070800a004737000070800a08c051cc107000070302002805474107000ca0300a004051040e70002201c0c0282610410701c620302026c010141080002203020340010e410700007030200180504036700007080af004051cc1070007c0f03b028010141070000c08005098320e41070000c0ec0a004050e4107000070301502805098107
  | 7, 1, 4 => 0x703020048570c81070000708001014ef1cc107000070302032c010147270000c004050c8410e410700007030d102801014107000070305a004570141070000703020028014781070005501c0c07002004057000072840c0700a014107000073d8203d412004107000070300101432434107000070800a004052442e70002002865004050e410700007030b402812004107000070300b2bc010141070000703020048090c8107
  | 7, 1, 5 => 0x733c20028050982e700007080010151f0402e7000070800f014260402e70005501c0c0a820028057000f701c0c0700a004107000ce01c2002805098107000070304a0800a0041070000703020008590141070002002805098730e410700007030200bc010141070000703020004052ac107001140301c028120041070002201c2002801040ee7000941540c0800a0143970002000801014100382e70000c0fc2000801014107
  | 7, 1, 6 => 0x7028010150d1cc1070005501d2303020028057000070f82002812004107000070800a048091cc107000070800a42c051cc1070000c080f915c050e4107000070300a004054887d70002201c0c0809f0041070000c0700a01410038367000070286516801014107000070302002805484107000dd030b20080101410701c750302000805040368000dd0302000805040367001200301c02801014107000070301c028010d4107
  | 7, 1, 7 => 0x4e01c2000801014107000070800a048571cc1070005508807030200080170000733c0a004051042e70000703c01014410402e70002201ca103020028107000070540a014100b8367000ce01c0a004051041070000703020028090405d70000a00405104730e41070002002858004050402e7000071d4fc02805040367000070302002924040367000550800a004050e42e70000708002004050382e70005501c0c0800a048367
  | 7, 1, 8 => 0xc08002014390403670000703020494010141070007c11820028010141070000708030004050402e70007e01c0c0800a0041070002401c20028010142e7000072e40c0800a0481070000703020028570405d7000070300a34c051041070000c08006004050e41070002201c2016c011cc1070004203020028120e4107000070301c00405260107000070302043caf004107001140301c004050c8107000070302007c010c8107
  | 7, 1, 9 => 0xc0809b008010140e70000c21c33028010147d729807030f30800a0141080000c02801014440400e70005501c0c080050c83670000703020028124a81070000703020004470c81070002201c0c02c0a0041070005e0302002929004107000070f820004050c8107000070807f004050402e70000703020028014a010700007030200280149c107000070800a04926004107000071301c028050403670005501c0c21820028127
  | 7, 1, 10 => 0x7030204bc0200410701c0c0800a048570400e80009401c0c0800201410700007030200292e0141070002201c0c080012601070000703020340010141070002201c1c028010402e70005501c0c0812d0280570005501c0c09c1c028017000070312c02805040367001140700a004051cc1070005501c0c0806f0040570000703020028014ac1070000c08002048010400e70005501c0c0700a014267000071d420028010141b7
  | 7, 1, 11 => 0x1502801014390402e70000703020004054c8107000753f00a004050e41070000703020354570141070000703020008014c41070000c0800a160120041070005501c0c0800a4100170005501c20028051cc367000070800a004471cc1070005503020028120043970000c34402004050e410700007030202bc05040367000200ccb002801014107000070302015c054c010700007030200080114c1070000708071008011cc107
  | 7, 1, 12 => 0x7030200293700410700007030860800a27010700007030200c0120041070004e01c2002805098107000550880703020028267000070301c029360141070000703135028010141070000c0800a3ac010e4107000070300a16405104107000070302002934004107000791540703020028017000070800a014260382e7000f715407030200283670013301c0c0800a004107000072040a004050402e70005501c0c07420028017
  | 7, 1, 13 => 0x70301300405040547000070700a0053b0141070000c08058004050c81070005503020004050c83970000702801014410382e70005501c0c0540a0040570000707084028010141070000c08033028010141070000c0800a14001014107000070800a4e8050402e700007030204e40101410700007030201fc120041070000c2180a3c0050e41070004c0700a004050e41070000703020028010413870000703020014ef040367
  | 7, 1, 14 => 0x70300a0150d04036700007030204fc010141070000703020004dc0c81070000703086028124f81070000713087028010141070002000801014730400e700007030200293d004107000070302012401014107000070800a004dc040ee70004e01c0a00405104107000070f40a004050402e700055088070300a004417000460302000801014107000071081c028c20141070000703020028014f0107000000700a004050382e6
  | 7, 1, 15 => 0x550800a004051cc3970002201c0c0805b0403670000c080af004050e4107000075100c04c010141070000708012004320402e70000703020029430141070000c0800a270010e4107000075080c0800a004107000070800a004050400470002201c0c0800a4d8107000070800a2dc050402e70000c02805104390403670000c08002004350400e70000c0803301801014107001410800a004055001070000c0800200405040567
  | 7, 2, 0 => 0x70304a0700a0041070002201c420800a308107000070800a049470402e70002201c20028014ec107000070301c0bc01014107000070302051801014107000f71540c0800a004397000070301c029450143670007c0f020028230141070000c3440a014260e410700007080cb004050b86470000c0800a08c050e41070005501c2003c010142e70002002858004051cc107000070302000801040d670002201c0c2c80a004107
  | 7, 2, 1 => 0x70301c029490141070000c0700a004050e4107000c403020028010141070002201c0c08085004107000070300a004531041070000c08001014ef0e4107000070302016c010400070009401c0c028051041070000703020028015201070000708030004051cc107000073d8203d4050403670005501c0c0a81c0280570000001c0c0800a0003660002201c0c070010c81070005501c0c0800a34c057000070300201426104107
  | 7, 2, 2 => 0x70800200405040ee7000070303d02812004107000070800a004100b85d70014c01c0c1800a0041070000c08002004050382e7000071b00c080010c81070014b154070302002801700007030205280a004107001140301c02805040367000072e8200080101410700007030200281f0403670000709c20028010402e7000070800a3080517c107000070303b028010141b70007c0f01c02801014107000070807f004051cc107
  | 7, 2, 3 => 0x220302016c010e4107000070308d004051041070000703020028015381070000c0800a048570e410700007030860800a07c1070000703020534010141070002201c0c0800a5143670000c028010150d0e41070002201c1c028011cc107000070f820028050403670000c0800a048090e41070000c0800a42c050e41070002201c0c3440a00410700007030202340509810700007030201c4020403670000737c13004050402e7
  | 7, 2, 4 => 0x70301c340010141070000703020028015441070002201c0c180020041070000721cb0028010147d700007030860800a11c1070005501c0c0800a1640570005e01c0c0800a0040870000703020028010141b70005501c0c0800a540017000070302032c12004647000070303d004050c8107000070300a1690b0141070000753c0c0800a004107000dd030201c402004107000072840c080020141070007c0883c0800a004107
  | 7, 2, 5 => 0x70300b008010141070002201c0c550200281070000c08002014100383670002201c0c0285a0041070012003020008010141070000703020029530041070000703020008010d41070000708092004050402e70000c080d0014260e41070000c080335480101410700007030202dc050c8107000f701c0c080020041070000c080d0008010141070001603020028010140e7000070300a00528434107000f6080f5004050e4107
  | 7, 2, 6 => 0x703020028d20141070000703020004055641070000c08071008010e41070000c08158004050e4107000070302055c01014107000070f40a004051cc10700007030df04c120041070004e154070800a0040570005501d560302002801701c0c0805800457014108000071080c0800a14c1070000c0800a048aa0e41070000c5540a004050e4107000071a80c0800a11c1070005e01c0c0805b0041070000c0800a07c010e4107
  | 7, 2, 7 => 0x703020420020041070002201c0c080d00041070005e01c110800a004107000070800a2dc051cc1070000c0800a160050403670005503020028050e43670000c0800a004470e4107000070302002805040c07000070302002805570367000070315b04c010141070003e0800a004050e4107000070800a01426040ee7000070800f568050402e70000707002004050402e70000c0f01c008010141070000c34001014410e4107
  | 7, 2, 8 => 0x70301c1240101410700007080cb004051cc6470005501d5e0800a004057000070802b004050402e7000070280101441040ee700007030200c0050403670000703020004320405d70002201c0c028015741070000703020028dc0403670000703087018010147d7000070a820028050402e70000c0cc1c02801014107000070302027c050981070000708012004321cc1070000703027080010c8107000ae0301c00801014107
  | 7, 2, 9 => 0x7108200281207c10700055030d1028010143970005501d620800a00405701c0c0800a15c0504161800007080b001801014107000070700a00405040047000075801c02801014107000070302016c013201070002201c20008010402e70005501c0c0800a0045370002201c0c1800a098107000070800a048100b83670005501c0c0800201426700007030201fc05040367000070301d1800a004107000070315f0800a004107
  | 7, 2, 10 => 0x70800a004730405d700022030200cc0a004107000070300b02805098107000ce154070700a0040570000703020028010003670005501c0c008010144170008301c0c0700a014107000070540a004050382e7000072840c028051041070002201c0c0700a0403670000c58c2002801014107000070302002835098107000f701c0c0800a098107000070301c03c010141070000709c20028011cc1070004c0700a004050400e7
  | 7, 2, 11 => 0x70301c02801040007000070300a00435104107000070700a014260402e7000070302000936014107000071b00c0800a040367000f701c0c0280110410700007080050c8100b8367000070700a004dc1cc107000070301c00812004107000070301c1c40a0041070000703020005660c81070005501c20028010142e70000703020028050416570000737c13004051cc1070000721820028120402e7000070300a04841590107
  | 7, 2, 12 => 0x2201c0c0800f0041070000c08030004050e4107000074080c0800a00410701c0c0800a0040503843800007030205a4010141070000c0800a004dc0e410700079250070302002810700007030b200801014107000070302a0800a0481070005501c0c0808d0040570000709c1c028010402e70000702801015680402e7000070302001426260107000070806f004050402e7000070302059c01014107000070302001801014107
  | 7, 2, 13 => 0x70302d028010141070016c03020008010141070002002812004390402e70000c028581680101410700007030203f4050981070002201c0c028011101070005501c0c080780040570000c0807f004050e4107000ce1542201c2002801700083088070302002810700007030200296b0141070000710820008c20141070002201c820800a0041070000008002004050382e600007080020053b014107000070300a0056a104107
  | 7, 2, 14 => 0x70301c028cc004107000ca0800a004050382e70002201c20028260402e7000070302a080050c8107000070303d028050403670000c0800a005710e41070000c0800a004055c00e70000703020028230141b70000c0800a014395bc107000070315b5b801014107000070301c028470403670000703020028015b4107000070800a410010402e7000070300101498104107000070302026c01014647000070302002801040087
  | 7, 2, 15 => 0x5501c0c028050984170000703020028014901070005503020340010143970017603020008010141070000703020004055d4107000070301c028010141b700007030200280104174700007030d1008010141070000703020008014781070005e01c0c080af0041070005e2b80c0800a024107000070800a004055cc107000220301c028010e4107000071d4200281f0041070005501cd80800a0040570000703020028015c8107
  | 7, 3, 0 => 0x70800a004050b85470000c08179004050e4107000553a4070302002805700007080f5004055e0107000ce250070800a014107000070302032c0519036700007030201bc120041070002201c0a004410402e70006c03020028010e4107000070301c028120981070000703020028015dc10700020004050c8390402e70000703020009450143670000703020048320403670000707002004051cc107000220301c02801024107
  | 7, 3, 1 => 0x7030200340a0141070000703020348053bc10700007030b20280509810700007030200280122810700007030200280510c3670000703086080120c81070005501c2002801014ee700007030200280914c1070002201c0c0800a238107000070303b028230141070007c0f0200080101410700007030205e8010141070005e01c0c0700a0041070000c08002004050e4107000070a820028051cc107000070302032401014107
  | 7, 3, 2 => 0x703020068010141070000c0f40a004050e41070000703020028015f01070000703002168010141070002201c20008011cc107000070301c014260c8107000070301c02805040c07000070300a4d805104107000070800a568050402e7000070800a4ec050981070002201c0c0800a0041b70005501c0c0809f0040570000703020028055ec10700007030200285714c107000070800a0487304036700007030270800a040367
  | 7, 3, 3 => 0x7030202bc010141070000721820028121cc107000070700a1940101410700007070b0028010141070000703020028056041070005501ca103020028057000070302060001014107000070a81c028050402e7000070800a34c050402e7000ca03020028120040e70000703027070010c81070000703020028055fc10700007030205480101410700007030df04c050403670000703020028055f8107000070317d0800a004107
  | 7, 3, 4 => 0x1c7503020028010405d80002201c0c21c0a0047d700094154070301c02805700007030d1028050981070000703020410010c810700007080050c87304036700007030860800a0405d700007030206080a0041070000c08012004320e41070000703015028120041070000c08071008010400e7000071080a3080510410700007028014ec051041070005508807030600280170002201c4c0800a0041070000c0800a2dc050e4107
  | 7, 3, 5 => 0x2201c0c080260c81070000709c1c028011cc1070002201c0c0ec0a0041070002201c0c0800a040c07000073d80c16801014107000070302060c010141070000c080cb004050e46470005501c0c02c0a004057000070301c02801320107000070806f004051cc107000070800a1950b0141070000c080c1028010140e70005e01c0c2d00a004107000070700a014261cc107000070301d080010c81070005501c0c0800a004357
  | 7, 3, 6 => 0x2002812004730e41070000c6140a004050e41070000c09c20028010e41070005501c0c080010149870000703015004050c81070002201c2002865004107000070300a51405104367000070f820028010140e70002201c202c00a0041070005501c1c028010142e70007c0f020028050981070000700c0a004050402e7000070302061001014647000070301c3e4570141070000703020004053bc107000ca03020004050c80e7
  | 7, 3, 7 => 0x70800a164050402e7000070300a00405434107000070300a0040561c107000070301c018010141070000c0800a004390405d7000071080c0700a0481070007503033028010141070002201c0c0800a0040870002201c0c00432104107000ce01d860800a0040570000733c20028120042e7000fb0301c0280101410700007030cb16801014647000070800f048010402e7000070800a410011cc107000ce01c2002812004107
  | 7, 3, 8 => 0xc0800a00405628107000220580c0800a0041070000c0803300801014107000070300a16805098107000070800a308050408070007c0f00a00405104107000070301c00805040367000ca0800a004051cc0e70002201c20028261cc107000070302a0700a0481070000703020028010142c70000c0814a02858004107000070800101432624107000941542201c0c0800a70000c37c13004050e4107000070318802801320107
  | 7, 3, 9 => 0x70302034c050c81070000763c2002801014107000dd0301c008010141070000763820028010141070000703020028264ac1070002201c0a004411cc1070000703020634010141070000733c20004050c82e700055088070800a0042e7000ce01c20004050c810700020004050c8730e41070002201c0c080f915c107000070fc20028010142e7000070302000405630107000ca03020028010d40e70000762c0c0800a014107
  | 7, 3, 10 => 0xce15407080020040570008301c0c080020141070005501c0c0700a04801701c7518820008010141080002201c0c080020403670000703020028122a81070000708003028010141070000703020004056441070000703020640010141070002201c110800a00410700020028050e4100b83670002201c0c080060041070000c0cc0a004050407d7000070300a00528104107000070302034005098107000070302a070050c8107
  | 7, 3, 11 => 0x5501c0c08117028017000ce3dc070800a0041070002201c0c08196004107000070301c028eb00410700007030201440101410700055458070302002801700007030d0004051041070000708002004dc1cc1070005501c0c0800a4d80570000c0807f004050400e700007030200040565410700007030200299400410700007030200299300410700007030200281217c1070000c08192004050e4107000070300200405110107
  | 7, 3, 12 => 0xc08002004056601070000765c2002801014107000220301c028010400e7000070304a0a820028107000dd0880c08002004107000070800a004530402e70009401c20028050402e7000070302032c1215c1070000c07002004050e4107000070a81c028051cc107000070800a34c051cc1070000703020008123501070000703020008010400070005501c0c2c80a0040570005501c0c0800a0143670000708002014260402e7
  | 7, 3, 13 => 0x7030200040567410700007030206700101410700007030270700a0403670000c080580045701410700007030200299b004107000076682002801014107000070800a048010382e70000766420028010142e70000c0803302805098107000d102801014390402e7000ae030202bc0901410700007030201bc05040367000070300d0700a0141070005501c0c070010143270005501c420800a3080570005501c20028014ec057
  | 7, 3, 14 => 0xc0cc0a004051041070000c0800a04839040367000070800a005a0040ee701c0c0807b0280504036801c0c0800a00405040178000070301c028055fc107000070302000847040367000071882067c010141070000703020164050c81070002201c15028010402e700007030206780a0481070002201c753f00a0041070000703002060010141070004e01c20028120041070000700801014410402e70000c0a820028050e4107
  | 7, 3, 15 => 0x70302003c05098107000ce01c20028010142e70005501c1c028010147370002201c0c2180a3c01070002201c4c0700a0041071880c08002004050400e80002203020008010e4107000070301c2bc01014107000070301d0800a04036700007030f30800a11c1070000703020008cc004107000ae0301c028090141070005501c0c3440a004057000070301c0289c0041070009401c0c08078014107000200285819401014107
  | 7, 4, 0 => 0xc21820028120e41070000c3041c028010140e70880703020028010404380004e01c20004050c8107000070300a01426110107000550880703020004327000f7154070301c028017000ce154070800a014267000ca03020028050383670000703020008010141b7000070301c028230141070000708001014320382e70000c6880a004050e4107000070302000405684107000070808d004050402e700007030200040547c107
  | 7, 4, 1 => 0x71ac0c0800a0481070000c08002004053bc1070000c080050c839040367000070300f004051041070000703015028050403670009401c0c0800a048107000070301c004053bc1070000703020691a30041070000c0800a16001014107000070305a004050406470000c0f40a004050400e7000551f03c0800a004057000070800a370261cc107000070302000812098107000070800a164051cc10700007030201c40a098107
  | 7, 4, 2 => 0x7030200c001014107000ae0880c0800a0241070000703020004056981070007c0f0201bc010141070000c0800a004056941070000703020028050402570000c0806f004050e41070000c3440a048010e4107000ce15407028010144170008301c0c028051041070000c0700a014260e41070002201c0c028410403670000713020008010141070005e01c0c08002004107000070302002826040007000070800a005a01cc107
  | 7, 4, 3 => 0x2201c0c0800a08c107000070800a004350382e7000070301c028120241070005501c0c0285a00405700007030201fc01014107000070301c0290b014107000070800a004051582e70000702801370411cc10700055088070800a004737000070300a3c00569c10700007080022cc010141070000703087008010147d70000703002048011041070002201c0c080af0041070000703071028011041070000c09c1c028010e4107
  | 7, 4, 4 => 0x703020004530c810700020028051cc39040367000070301c0281215c107000070300a004056a410701c62030205b8010141080009401c0c080050c810700007188203d4010141070000733c20029360142e7000070300a004410400070000702805098410402e70000703020028120408b70000c0800a004056a0107000070303b00801014107000070302000805040c070002034001014390402e7000070308702801014437
  | 7, 4, 5 => 0x2203020028260e41070002002801015ad0e42e700007030206b00a0041070000708002194010141070000703020234120041070000c34401014320e4107001ab030200280101410700007080b0008010141070002201c0c0705b0041070000c07420028010e41070002201c0c080013bc1070000733c20028050b8367000070800f014100b83670000703020005aa0c8107000ce01c20028050403670000c0800a410010e4107
  | 7, 4, 6 => 0x7080cb028050b83670000703020008013201070000c081b3004050e4107000070302002801041b270002201c0c0800a42c1070000708002014261cc107000073d81c3d401014107000070300a11c41040367000941540703020008057000076c420004056c01070000703020028050981b700007031af0800a048107000070800a005ae1cc1070002203020070020041070000730c0c0800a0041070005501c0c080d0004057
  | 7, 4, 7 => 0x943dc0703020028107000070302000801014107000076d40c0800a004107000220300a004410e41070000700c1c02801014107000070301c0281f00410700007030205e401014107000070800a004531cc107000070300a33001104107000076d020028010142e70002201c0c028014341070005c01c0c0800a0041070009401c20028051cc1070000c0540a004050e4107000070302a08049014107000070809f004050402e7
  | 7, 4, 8 => 0xc080d0048010e4107000fa01c20028010141070000703020028010385d70000700801014411cc1070000001c0c0800a004086000070301c1c4020041070005501c20008010142e7000071d40c0180101410700007031b60800a0141070000c37c20160010141070002201c0c0800a0044d70000713020028050981070005e01c0c0800a098107000070300a004051041b7000d102801014730e41070002201c0c6200a004107
  | 7, 4, 9 => 0xf701c20028010402e700055030200cc0a0040570000c0700a0040504091701c0c0800a004050403180005501c0c0700a014367000070301c0280111c107000070800a005ba1cc107001b901c0c0800a004107000071080c080020481070000703020028126e01070000703087028050987d7000070300a04826104107000fb0302000801014107000076dc0c0800a004107000070f81c028010141070002201c60028010402e7
  | 7, 4, 10 => 0x702c0a004050402e7000073f00a004056f8107001bd01c0c0800a0040070000c0800a004056b4ff7000cf0800a004050e42e7000070800a004056f01070002003c01014390402e7000070304a0a81c02810700007080cb194010146470005e01c0c028011041070000703020029bb048107000ce0800a004050e4107000070800a004350402e70002201cf6080f5004107000070303b028050981070002201c0c2d00a004107
  | 7, 4, 11 => 0x708001014980402e70000703006004050407d7000070302004c1215c107000070300509832104107000070300a01441040c07000070800a194050981070002201c0c02801704107000070800a04801040ee70000c0a81c028050e410700007080b0028050981070000c0800a34c050e4107001140880c0700a0041070000703020009c001410700007030860c0f0014107000070808d004051cc1070005501c0c6fc20028057
  | 7, 4, 12 => 0x70800a610010142e700007028650040510410700007030200281251c1070005501c0c02801014447000072c00a00405104107000070302002826320107000070800a005c21cc1070004e01c20028050403670008315407030200280570005508807030200283670000c07002004050400e70002201c3e0800a0041070005501c0c0800f0040570000001c110800a004106000070800a0140e0b8367000070302027c12004107
  | 7, 4, 13 => 0x702805098411cc1070005501c0c70c200280170005501c0c0800a0040070002034001014730e41070005501c20028050982e700007031850280101410700094154070300a014417000240301c028010141070000705402004050402e70005501c2002801370737000070800101432040ee7000071d4fc008010141070005501c0c08002048017000072840c0800a0481070005501c0c0807102801701c750300204c01014108
  | 7, 4, 14 => 0xc0800a164050e4107000070301c02805040257000070301c0280137010700007030f915c051041070000703086008f0014107000070300b028120041070000708001015120402e7000071301c008010141070000703020018050981070000703020028010147a70000703020029c50141070000c0700a16001014107000070300a00441320107000550301c028010143970000703020008eb00410700007031c40800a048107
  | 7, 4, 15 => 0x71080c02812104107000070700a048010402e70002201c0c180010c81070005501c0c0800a11c367000070302002853040367000070301c1fc010141070000703020029c70045d701c0c08002004050404380000c0800a1610b0141070005e01c4203020028107000070800a004055842e70005501c0a004051042e7000072840c080050c8107000070301c0c0010141070002203020008010400e7001c60302002801014107
  | 7, 5, 0 => 0x703020028015981070004e0800a004050e4107000550880c0800a0043970000703002014410403670001601c15028010141070005501c0c0800a3300170000703020004350c810700007030200296d098107000070800a4d8050402e7000070809f004051cc107000f701c0c080010c81070002002801014390382e70000c3440a01439040367000070300600405104107000070302004801260107001c901c0c7200a004057
  | 7, 5, 1 => 0x1cc01c0c0800a0041070000703020248010141070005501c2000801014737000070302026c01015cb70000703020029450045d7000220301c02802004107000070302012005040367000070302002801041ca700007030860800a14c1070000c0700a014260400e7000072c80a004050402e7000ae030200080901410700007030200089c004107000dd0302000805098107000070300b004050c8107000220302002858004107
  | 7, 5, 2 => 0x70540a014260402e700007031d00280101410700007130c10280101410700007030201bc010141b7000071d4fc028050981070002201c60028011cc1070000707001014320402e7001cf01c0c0800a004107000070302073802014107000f715407030200080170005501c0c0800a0482670002201c0c08030004107000070302000823014107001cd01c0c0805b0041070000c09c1c028010400e70000c08033028d3014107
  | 7, 5, 3 => 0x70302002801750107000070302003d5a0141070000702c0a004051cc107000070302074c010141070000703013004057481070005501c4c0800a004057000070800a004351cc1070005517807030200280170005e01c0c0800a12c107000f701c20028011cc107000070302a07049014107000dd03002004051041070000c081d1008010141070000703020234050403670002201c0c0807f004107000071b00c0700a004107
  | 7, 5, 4 => 0x5501c0c080050983270000c76020028010141070005501c0c0ec0a00405700007030200280175c1070005501c0c0800a014c070000c0800a004530e41070000c081d602801014107000073440a004050402e70009403020028050e410700007030200281204080701c75030025b801014108000071301c028050981070000c08002014260e41070005501c0c028120044170000c02858754010141070000c0800a004392a4107
  | 7, 5, 5 => 0x5501c20028650040570005501c202c00a004057000070303b1bc010141070000c00801014410e4107000da01c0c0800a04036700007030200ac010141070002201c20004320402e70002201c0c080017681070000703020028300481070000703002004054341070000708001014981cc1070000703020008120241070000c0800a2a80576410700007030200090b014107000070300a3ac01104107000070800a514050b8367
  | 7, 5, 6 => 0x5501c2002805098737000070301c048010c810700007030202bc05098107000070800a048014ec10700007031a2028010141070000703020049070c810700007030200c0c2014107000070301c028b7014107001db03020004053bc1070005501c0c004050c8417000200700a004050382e70000c080d001439040367000070f8201fc01014107000070800a0142e1f436700007030b20281200410700007030200081215c107
  | 7, 5, 7 => 0x70800a014100d8ee70000703020784010141070000c0700a005e001410700007030200280177c107000070285a004050402e7000070301c32c0101464700007031de02801014107000f7154070302002826700007030204d8050c81070000703020214120041070000c0808d004050e41070000703020774020141070005501c0c0800a004c870000c080d0770050e410700022030890800a004107000070309d0800a004107
  | 7, 5, 8 => 0x7030d102812004107000070302027c05040367000ca01c0c0800a004007001e403020028010141070005501c0a004051047370000703020014263bc10700007030af00405104107001140301c0080101410700007030200081f00410700007030b2004050c81070002201c0c0f40a004107000ae0300a024051041070002201c2803020028107000070300a2700110410700007031e3004057881070005501c0c080f915c057
  | 7, 5, 9 => 0x2201c0c0800a2dc107000070f020028010141b700007030204b40a0141070005501c4203020028127000070700a048011cc107000f7154070300a004417000070300a004055a01070000710820308050c81070000c0a81c028050400e700007080014ec050c8107000070302032d0b014647000070302079401014107000071a80c0800a048107000070300a08c051041070000c344d0004050e410700007030201bc01014107
  | 7, 5, 10 => 0x70308f0800a048107000077a00c0800a004107000070300a0142643410701c0c0807b02801014108000792505501c0c0800a70000703001014ef104107000070800f004050382e70005501c0c0800201436700007030200080111c1070000703020029e701410700007080d0004050402e7000070800a4d8051cc107000070301c028010405d7000070f8200080101410700007031e60700a0141070005501c0c08006004057
  | 7, 5, 11 => 0x707001014321cc107000070f83d028010141070002201c0c0805b0981070000703020028350403670007901c0c0800a004107000f701c0c0800a04036700007030d1004050c8107000380301c028010141070005e01c0c0800a024107000070302002801015e97000070301d0805b0041070000c02805098410e4107000072c80a004051cc1070007c0f020028120041070002201c0c080cb0046470002201c0c1800a040367
  | 7, 5, 12 => 0x5501c0c7ac0a0040570000703020005663bc107000070300a1681200410700007031ea00405104107000550301c028010140e701c0c08002004050401780000703087028d30147d700022030340800a004107000070306002801040007000553740c080020040570005e01c0c0800a15c107000070300a04809104107000070300b02805040367000070300a42c051041070000703020514050c8367000070800a004056b42e7
  | 7, 5, 13 => 0x7030200281f098107000070300a004057b41070000c0809f004050e41070005501c15028010142e70000703020014980403670005501c753f00a004057000200cc0a004050402e70000703020004057b06470002201c0c16c011041070007c0f020004050c8107000070700a014100b83670002201c0c37c13004107000073d8203d405098107000070f820028b7014107000070300a04857104107000200280101439040ee7
  | 7, 5, 14 => 0x70305a004050c8107000550302000801014397000a103020028050e41070002201c20004321cc10700007030203401200410700007030201c402098107000073d8f500405104107000ce2505501c200280570000703020028057bc107000240302000801014107000070800a514051cc3670005501c0c0800a3ac01700007080b0028d30141070000c7b81c02801014107001140301c02805098107000073440a004051cc107
  | 7, 5, 15 => 0xf703020028010e41070000c0800a024057d01070009401c0c0800a7cc0570000c080d0004057c8107000070302000801370107000ce01c2002801014107000dd03020004052601070002203060028010e4107000070300a07c011041070000703020028017c4107000070f820028050981070000703020009f00041070000c08058008010141070005501c0c2180a3c00570005501c0c0817a0040570005501c4c0700a004057
  | 7, 6, 0 => 0x4e01c20028010140e70000703020004057e010700007030207dc010141070005501c0c02805104367000070300a00447104107000077d820008010141070000708002048010402e7000070f80a004051041070000708071028010402e70000c02c0a004050e4107001f50301c028010141070000702801014440402e70000703071008011041070000c0800a004350e41070008301c20028050402e70002201c20028100b8367
  | 7, 6, 1 => 0x703020018d30141070000c08033028120041070000c0700a004057e81070001c02801014390402e70005501c0c080af00405700007031f904c010141070014b01c0c0800a004107000070301c02812040367000070800a004100002e7000f60302016001014107000552b80c0800a0240570005e01c0c1800a0041070005501c0c0800a27001701c0c0800a00457040008000070285a004051cc1070002201c0c55060028107
  | 7, 6, 2 => 0x7030860700a04810700007030206785701410700007030201bc230141070000c080cb1600101464700007030b2028050403670000703020029fe0041070002002801014397f4107000070302032c01014547000070303d1fc01014107000070800a004057f02e70000703020028017ec1070000c08002014260400e70005501c0c0800a08c0570002201c0c07002004107000ae01c0c080300141070000c08001014980e4107
  | 7, 6, 3 => 0x70300a004058001070000c08033004050c8107000070302003c120041070000c0800a16005098107000550302002805098397000070301c014320403670000c00801014410400e7000070800a4ec05040367000070800a11c100b836700007030201fcb7014107000071b00c080020041070002201c0c0a82002810700007080d0004051cc10700007031ff004050c81070005501c0c08001014ef7000070300302801014107
  | 7, 6, 4 => 0x20401c1d0800a004107000070800a0040506c2e700007030200280506e0370005501c0c0800a0480970005501c0c0800a42c0570000703020028dc09810701c0c0502002801014108000fb1540c0700a004057000070300a04801110107000220800a004390402e7000ce154070800a048017000070800a00405808107000070301c1bc01014107000070800a330010402e70000c8040a004050e4107000070800a004050b88b7
  | 7, 6, 5 => 0x70302081c01014107000070303d00801014107000070800a048260402e700007030d1028050403670005501c0c0800a04857700007030201fc050981070000c0285800405104107000160800a004050382e70000c0700a00405040ff7000070800a00405818107000550300a0040510439700007030600280132010700007030200280168010700007030200c0050981070005501c0c028010150d7000070302002801016057
  | 7, 6, 6 => 0x7030203f8013201070002201c0c080320403670000c0800a4d8050e41070000703030004051041070005e01c20028010402e70002201c0c8240a004107000070301d0700a004107000200cc0a004051cc107000070300a004dc1041070000703208004050c8107000071080c0800a11c107000070700a0147304036700055088070302016c0170000c0700a048010e4107000070308f04c01014107000070800a00473041387
  | 7, 6, 7 => 0x7c0f020028050403670000c2c80a004050e41070000721c0a004050b87d70005501cf6080f50040570000702812004410402e7000070320a0280101410700007030201c4010c81070002201c0c0806f004107000070307f00405104107000ca0301c028010140e70002201c0c0700a0981070000703020008b7014107000070800a5153b014367000070300101432110107000ce15407080010143270008301c0c080050c8107
  | 7, 6, 8 => 0xc08002005e00141070000c07001014320e41070000c0800a00405834107000420800a308050e4107000554500c0700a00405700020028014ec050e41070005501c0c0800a07c0170000703020014328301070000703020004320400070000708005098320402e70000001c2803020028106000070ec0a004050402e7000070800a014100b8c070020b01c0c0800a0040570000708001370321cc1070007c0880c0700a004107
  | 7, 6, 9 => 0x702801014441cc107000070300a168050403670000703020028012a41070008301c20028051cc1070000703020840010141070002201c20028730403670005501c0c0807100801700007030200281269c107000070302032c59014107000070303d028b7014107000070302083c0a0481070000703020028016b81070000c0800a770050e41070000c0800a26c010140e7000071b00c0800a098107000070320e02801014107
  | 7, 6, 10 => 0x70302011c3204036700094154070800a0142e700007030200040584e127000223280c0800a0040e7000071b00c028011041070005501c0c0800a0044770000c3440a004058441070000c424200cc0a0041070000708002048011cc1070000703027080020041070000708071028011cc107000ce3dc5501c2002801700007004050c8410402e70005501c3e0800a0040570000703020028120041b7000070302049405040367
  | 7, 6, 11 => 0x2201c0c8580a0041070000713020028120041070000703020330010c8107000070303d0280509810700007032150293e0041070000733c1c028010142e7000070700f004050402e70002201c20028010002e7000ce01c1c028010141070000c0800a514050e43670001c02801014730e4107000070800a004c80402e70000703020028014c4107000070800a004730400070000703020008010405d7000070302000a14014107
  | 7, 6, 12 => 0x70302002812040c070000702801016190402e700007030201c4012601070000703087028120047d70000703020004050c81b7000ae030340800a014107000070301c028d3014107000070302012001014107000fb6640c0800a0040570000703020028018601070000703020028016e81070003c0800a0040585c10700007080f915c050402e70000703020340050403670002203020004320e41070002201c0c0540a004107
  | 7, 6, 13 => 0xc08058004050406470000708006004050402e70005503020008010140e70000710820028120402e70000703020234010141070009415407030201e0057000070300a00405868107000070800a11c730403670000703020048260c81070000703020341dc014107000070303b02812004107
  | 8, 0, 0 => 0x70302032c0115c0504200001c0c0f02000801014108000070302002a1b0040504200001c0c08002004d401410800007030860800a014100da00001c0c080f9028570141080000703020028124f8010420004500c0800a004050e41080000703020028010145f04200001c0c0800a2a801014108000070800a004050402e1920000880703020028010402e8000070302002801015ad04200003020028013c0050e41080002201c42030200280104200001c0c0280101432104108
  | 8, 0, 1 => 0xc0800a004050e4100da0003385501c20028010141080000001c2002801014103b9c0001c2002801014738701080000c0800a004051043904200001c0c0819e0280101410800007080cb028650040504200001c0c0800a00405434108000070302002802014100da00008807030200280112c10800007030200cc0a004050420002b8070302000801014108000071a80c0800a014100da00001c0c0800a018010141080000001c0c0280509841041c000000c080d0004050e4107
  | 8, 0, 2 => 0x70302002801015fc04200001c0c0800a048010405d8000070301c02801014730420000005501c0c080020040570000001ca10302002805041c0001c0c08002004050981080000c21820028010143904200001cf6030200280504036801c750302002802004050424003740c0800a0080101410800007030200280187805042000000070302027c01014107000dd01c0c0700a0040504200001c0c0809b008010141080000703020028120041019200001c0c8742002801014108
  | 8, 0, 3 => 0x7030200280101598042000000070300b02801014107000dd0880703020028010420000302002802004050e41080007c01c2002801014100ba000154ca01c0c0800a0040580000001c0c0800a00435041c0001c0c0700a004050e41080005501c0c0800a004c2016000000f701c0c0800a004107000070303c0800a0142604200001c0c0800101432040648000071ac0c0800a004050420000002201c0c1800a004107000070302087c0a00405042000250070302002801014108
  | 8, 0, 4 => 0x2201c0c0800a004390420003d80c0800a004050e4108000ae01c0c028010144104200001c0c21c20008010141080000001c0c0800101498041c0001c2002801014730406480000703020028010141006e000000070700a004050402e70002201c0c0800a0047304200001c0c0700a00457014108000070303c028010144104200001c7503087028010141080005501c0c0800a004050ca00001c0c0800a004050408b8000ae01c0c0800a0142604200001c0c0700a00409014108
  | 8, 0, 5 => 0x70300a004050984104200001c0c0800a88001014108000070302002801014ef0420001f007030200281200410800000088070800a004100b9c0008807030200280115c10800007080f902801014100ba00076c0703020004050c8108000070308702801014101f600001c0c0800a0040574810800000154070302002805099c0001c0c37c2032c010141080002201c0c0800a0040904200001c0c78c20028010141080000703020028af0040504200001c0c6bc2002801014108
  | 8, 0, 6 => 0x5501d9903020028010160002b8071080c0800a0141080002201c0c0800a0041000200000007030b20280101410700007030870800a014260420001f00703020004050c8108000941540703020028050420000000703020029360141070000703020029bb00405042000000070301c02812004107000070302000801014100ba000884070302002801014108000071080c080020040504200001c0c0800a004056e01080011a01c0c0800a004050420000005501c0c02801014417
  | 8, 0, 7 => 0x7c01c20028010147304200001ca10302002801014108000073d820028f50040504200001c0c21c0a004051041080000703020029470040504200001c0c080f9028120041080005501c2002801014100ba000000070301c004050c81070002201c0c0801c028010420000000710820028c20141070000001c20028014ec05041c0008807030200285b004108000070302004c0115c0504200001e2303020028010141080000703020028018880504200001ccf0301c02801014108
  | 8, 0, 8 => 0xfb01c0c0800a004050420000000703020029450143670000001c1c0280101473041c0001c0c080cb0290b01410800007030df0700a0040504200001c42030200280509810800007030201c40a008010420000880733c0c0800a0041080000001c0c3440a00405041c00154070303c0800a00405800007031c40800a0040504200001c0c0800a01410190368000ce15407030200280101600001c0c0800a004057d0108000070301c32c0a00405042000058070302002801014108
  | 8, 0, 9 => 0xdd01c0c08002004050420000002201c20028011cc1070002201c0c37c200280104200001c203e40a004051cc1080005501c0c61820028010160001540703020028120041080005e08807030200280104200001c0c02801014410402e8000071080c0280101441042000088070302032c0a004108000001f03c0800a00405041c0029807030200280101410800000088070302000432041c00154ae01c0c0800a004058000070302002805098100ba00001c0c080f9004050c8108
  | 8, 0, 10 => 0x70302002801898050420000000703020340010141070000c0800a004050e54004200001c0c89420028010141080005501c0c080010143204200001c0c08002004051cc1080000703020028010157804200001c0c0800a004057b01080000c0800a004050e4101920001540703020028010142680000c0800a008010141003a00015407030200291900405800007030208900a0040504200001c0c0700a004050400e80002201c0c080fc02801042000000070300a16801014107
  | 8, 0, 11 => 0x7031f90800a004050420000000708002004050402e700007030200080115c0504200015407030870800a00405800007030200287f0040504200001c0c0800a004050422780005501c20028010147304200001c0c0700a3d4010141080007c01c0c0800a014100da00001c0c0800a0c001014108000070302000801024050420000880703020028010400e80002201c0c0800a004c804200001c4c03020028010141080000703020008010143904200001c0c0800a00405040808
  | 8, 0, 12 => 0x2201c0c0800a3d40104200001c0c0800a014261cc108000070800a004050c8100ba0002b8070302002857014108000070322b0800a00405042000328070800a004050402e80022a01c0c0800a004050420000000c0803302801014107000ae01c0c0800a024050420003740703020028050981080000001c0c0700a014100d9c0001c0c0800a004055c0108000070302041c01014320420008a407030200280101410800007030200280509a280420003dc5501c0c0800a004108
  | 8, 0, 13 => 0x880703020028100d9c001540703020028010142e800007030203e40a014100da00001c0c0800a014260e41080000001c0c0800f00405041c0001c0c0800a0040585c1080005501c42030200280101600001c0c0800101432418108000071a80c0800a0040504200001c0c3cc2002805040368000070322d0800a0040504200001c750301c028010141080000c080cb028580040504200001c0c0800a8b001014108000dd01c0c028010144104200001c0c081d102801014108
  | 8, 0, 14 => 0x301c0280101439041c000000703020028010400070000001c2002805098100b9c0001c0c02801014410e4108000070301c0294500405042000000070800a004dc1cc107000070308f0800a004050420000000703020008120041070000001c0c0807102801041c001f00c0800a004050e41080000001c0c0280101444041c00000ce154070800a0040570000703020070020040504200001c0c02801014411cc1080000020c070302002805041c00724070302002801014108
  | 8, 0, 15 => 0x70302032c020040504200001c0c080c1028010141080002201c0c0800a5140104200001c0c080cb028010146480002201c0c0800a04c010420000000703020028470403670023001c0c0800a004050420000000702801014410402e70000703020028120043204200001c0c0280115c051041080022f01c0c0800a0040504200001ccf0302000801014108000ca01c0c0800a04801042000088071d40c0800a004108000070300a004090144104200001c2002801014738b8108
  | 8, 1, 0 => 0x7030208c40a004050420000000708002004051cc10700007030df080020040504200001c0c0801c0280509810800007032250700a004050420000000703020028010141b70002201c0c0800a004101f60000002203020028010e4107000ca01c0c08001014320420000000703020028cc0041070000c080f9028010143904200001c0c08001308050c81080000703020028120045304200001c0c21c20028d30141080011401c0c0700a00405042000154070302002805040368
  | 8, 1, 1 => 0x70301c02801014100da0000000703087028010147d70000001c0c0281200441041c0001ccf030200280509810800007030200099f004050420004502201c0c0800a004108000ca01c20028010147304200000007130200280101410700000178070302002801041c0001cf60302032c01014108000071300c0700a0040504200001c0c37c0a04c010141080002201c0c0800a004f004200001c0c0800a004050409180000001c0c0800a04826041c0001c0c080fc00801014108
  | 8, 1, 2 => 0x1c202c00a00405041c0001c0c080cb028050981080005501c0c0800a004051ce00001ccf0300a00405104108000070302002801015300420002b8070800a004050402e80005503020028010143904200001c0c08002004050400e80000703020028010155c04200001c0c0800a00405870108000070300a004051050d0420000000703020014260c81070000001c0c0ec0a00405041c00000070302002805040c070005537407030200280101600001c2002801014321cc108
  | 8, 1, 3 => 0x7030203f00a01426042000000070800a014261cc1070002201c0c0800a004100da00001c0c37c200280509810800007030200285800405042000154070302002801014398000002505501c0c0800a015c008c80703020028010141080002401c0c0800a004050420000000703001014321041070002201c0c0800a004410420001f0071d4200280101410800007030203540a00405042000000070800a1940101410700007030150800a0040504200001c0c2181c02801014108
  | 8, 1, 4 => 0xc0800a004050e4103fe00001ce30302002812004108000070303c0800a0480104200008807030860800a0041080000703020008f5004050420000000702801014411cc10700007030df02801014410420000005501c20028010142e7000070800a00405098100ba00015407030200280115c058000071880c0800a0040504200000007030203e457014107000070301c028020040504200015407030200280102405800007030cb0280101441042000000070302002801320107
  | 8, 1, 5 => 0x7c01c0c0800a0040506e00001c0c0820f02801014108000ca01c0c0800a014100da00001c0c0f020004050c8108000078d00c0800a00405042000088070302002802004108000070800a004051ce3304200001c0c0800a014260400e80000703020004050c81084a00001cf60301c028010141080000001c0c08002014100d9c0001db103020004050c8108000ae01c0c0800a048010420000000703020018010141070000001c420302002812041c0001c0c0800a004056f8108
  | 8, 1, 6 => 0x154070302002812005c0001c0c224200280101410800007030860800a3080504200001c0c0800a1bc01014108000071d40c028130040504200015407030200700a0040580000703020028050c8100da0000000c0700a004050400e7000ae01c0c08001014320420008d4070302002801014108000071d40c0800200405042000000dd0302000801014107000070300a004051041003a00001c870800a004050402e800007030c10700a0040504200001c0c0800a0040569c108
  | 8, 1, 7 => 0x70302032c0101410192000000071301c0280101410700000030200080101439041c001f0070303b028010141080005501ccf030200280101600001c0c08001014326c0108000ae01c20028010147304200001c0c0800a006360141080000001c0c0800a3ac01041c0001c0c08002514010141080000703020028f50142604200001c0c0800204c010141080000001c1502801014100b9c0001c0c0800a014266e01080000001c753f00a00405041c00088073d80c0800a004108
  | 8, 1, 8 => 0x7030870800a04801042000154070302032c0a004058000073d80c080130040504200001c0c08002004f0014108000ca0302002801014390420000302002801308050e41080000703020028010141010e0002b8070300b02801014108000070300a3d4010144104200001c420800a004050402e8000001540703020004050c9c0076c0703020028010141080000703020004050983204200001c0c0800a00405040c08000070302000801014101f60000000703086028f0014107
  | 8, 1, 9 => 0x7030340800a0040504200015407030203f00a00405800000154070800a004051cdc0001c0c08237028010141080005501c0c37c200280101600001c2002801014261cc1080000001c0c080af00405041c002505501c0c0800a004058000002b80c0800a02405041c0000007030200289c004107000071d40c0800a014260420004500703020008010141080000c0800a004050c839042000000070300a01441040367000070302002801780050420001540703020028017cc058
  | 8, 1, 10 => 0x71080c0800a0480104200001c0c080020040510410800000030200280509839041c0001c380302002801014108000070800f02801014100ba000030d10800a004050e41080000001c0c08001014ef041c0001c0c0800a514050981080000703020028130142604200001c0c0823902801014108000071d40c028010144104200001c0c0800a8e00101410800007030870800101432042000000f7154070302002801700007030860803000405042000000070302002823014107
  | 8, 1, 11 => 0x703020028010163a04200001c0c0f0200280504036800007030f30800a004050420000000c02801014410e41070000721c200280101473042000000070300a004054341070005501c0c0800a0040503a00001c0c080025b8010141080000001c0c0800a04809041c0000007030200290b014107000070300a514010144104200001c0c0800200405040368000070302002812004100ba00001c0c0800a014260407d80020408807030200280104200001c2002801014733a8108
  | 8, 1, 12 => 0x11401c0c02801014410420004685501c0c0800a004058000dd01c2002801014100ba000000073d8203d4010141070005501c0c081c8028010160008f0070302002801014108000ae01c0c0800a014100da00001c0c08001014320402e800007031ee0800a0040504200001e3b03020028010141080011401c0c0800a0142604200001c0c2182000801014108000071080c08001014320420000002201c0c0805b004107000070301c028010141019200000007030200281215c107
  | 8, 1, 13 => 0x70302002801015fa04200001c2002801014390402e80000c0f02002801014390420000005501c0c0800a0143670000001c0c0800a00447041c00000070f8200280101410700007030208f40a0040504200000007030201c4020041070000703020028050984104200001df503020028010141080002201c0c0800a0041019200001c420800a004051cc1080005501c0c0800a3d4010160002b807030860800a014108000004500c0700a00405041c0000007030200281f004107
  | 8, 1, 14 => 0x30200080101410039c003740703020028120041080007c01c0c0800a08c0504200001c0c08013004050406480005501c75030200280101600001c200280115c050402e80000703020029100040504200001c0c2182002805098108000070300a00405104100da00001cad0302002801014108000ae03020028010143904200001c0c0280101441042278000070800a00409014100ba00001e3e0302002801014108000073d80c08002004050420003c4070302002801014108
  | 8, 1, 15 => 0x7032400800a004050420000302002801014260e4108001cd08807030200280104200001c0c0800a00405040ff8000ca03020028010141003a00001c0c0800a41c010141080005501c0c0800a514010160001540703020028130040580000703020028120047304200008807030201800a0041080007c01c0c0700a004050420003ec5501c0c0800a00405800007030870800a014100da0008fc0703020028010141080000703020028020142604200001c0c2180a00405104108
  | 8, 2, 0 => 0xc0800a004050e5f20420003280703020028010140e80000703020004050c87304200001c200700a004050402e8000073d80c0800a0142604200000007030200c0010141070014c08807030200280104200001c200280101473040ee80000001c0c0800a004dc041c001540703020028010147d8000070300a008010144104200040c070302002801014108000070302002812004390420000000c0800a16001014107000dd01c0c0800101432042000000550302002801014397
  | 8, 2, 1 => 0x70301c3e40a0040504200001cf60300a0040510410800007032420800a0040504200001c0c0800a014100b83680000703020004050c8390420001551401c0c0800a004058000dd01c20028010147304200001c42030200280504036800007030200288d00405042000000070800a048010402e70007c08807030200280104200001c0c0800a004050405480000703020028010162e04200000007030201fc01014107000070302002a41004050420001540703020028013c0058
  | 8, 2, 2 => 0x70800a004090147304200001c0c08001016130c81080000c080d0028010143904200001c2032c0a004050402e80005501c0c0800a0040510600001c2002801014730e410800007030200280190c05042000000071b00c0800a0041070000001c20004050c8100b9c0001c0c0800115c050c8108000075100c0800a0040504200001ccf0800a004050402e800007030203540200405042000030870800a004050e410800000088070301c02801041c0001c0c08001024050c8108
  | 8, 2, 3 => 0x7030200281268c0104200001c0c0800a049290041080005501c0c2182002801016000154070301c02801014108000070302002801015220420000302002801014390402e80000001c0c0f40a00405041c0001cb90302002801014108000420302002801014390420006f42201c0c0800a0041080000737c2002801014100ba00001c200280115c051cc1080002201c0c080f90280104200015407030200280101436800007030200700a0480104200001c620302000801014108
  | 8, 2, 4 => 0x7030d10800a0040504200001c2002801014100382e8001c9154070302002801016007030200280115c050400e9000070302032c0a0480104200001c0c0fc20028010141080000001c0c080cb00405191c001540703020028020040580000001c0c0801200432041c00088070301d0800a0041080000001c0c0800a2dc05041c0001c0c0800a004054a8108000070302027c0a0040504200001c0c0801c004050c81080000733c0c0800a0480104200001c0c0800200405040648
  | 8, 2, 5 => 0x1c0c37c1300405041c0001c0c56c20028010141080000001c0c0800a00410175c0001c0c080fc028120041080000001c200281200473041c0001c0c37c20028120041080000001c0c09c2002801041c005040c0800a004050e4108000dd01c0c2c80a00405042000374070302002805040368000070801c0280101473042000030870803302801014108000079100c0800a0040504200001ccf03020004050c810800055088070302002801042000178070302002812004108
  | 8, 2, 6 => 0x703020028120041003a00001d990302002801014108000070300a004051064604200001c0c0800a00405041cb800007030203f001014320420000000708001014321cc10700007030df0800101432042000178ae01c0c0800a0041080000703020028050e4100da00001c0c0800a014260406480000733c20028010147304200001c0c0800a00405260108000079140c0800a0040504200001c0c080cb004050c81080005501cf6030200280101600001c0c0800a01473040368
  | 8, 2, 7 => 0x71d42002801014100ba00001c0c08001014320400e80001601c2002801014100ba0003380703020028010141080000c0800a004051cc3904200001c0c0800a00405042128000070800a51c01014100ba00001c0c3440a004050e41080000737c20028010147304200001db103020028010141080007c01c0c08002004050420003740c0800a004050e41080000001c20028050402e0d9c0001e470302002801014108000070300a004051041019200001c2032c0a004051cc108
  | 8, 2, 8 => 0x703020004050c8ef04200001c46030200280101410800007030200700a014100da00001c2002945004050402e8000070800a04c01014100ba0000302002801024050e4108000ca01c0c0700a004050420003c80703020028010141080000001c0c0a82002805041c0001c0c0700a004c20141080000703020028f50480104200001c0c0800a01426040c080024801c0c0800a0040504200001c0c78c20004050c81080000c0800a004050e611042000000070301c00801014107
  | 8, 2, 9 => 0x70800a004f0014100ba0001f007030200280509810800007030203d4010143204200001c0c92420028010141080000733c0c0800a4d80504200001c2002801014100b87d800000088070302000801041c0001c0c0800a004350400e800007030200289b0040504200001c0c0800a0040504056800007030203e402004050420000002002801014390402e70000c0800a0045701439042000000070302002812040367000070301c028010143204200001c2002801014730400e8
  | 8, 2, 10 => 0x1c0c0806f00405041c001f0070300a004051041080000001c0c0700a01426041c000880703020028010c81080000c0800a2a80101439042000450070800a004050402e8000070302034001014390420000000703020014320403670000c0800a004056b43904200001c7503020028120041080002232807030200280104200001c0c0800a71c120041080002201c0c0800a004c204200001c0c0800a464010141080000001c0c2182002812041c0001ccf0302002805040368
  | 8, 2, 11 => 0x7030df0800a014100da0000000c0800a048010e41070005501c0c080020040504200001c0c0821f02805040368000071d40c08001014320420001540703020028010146480000c0801c02801014390420004500703020234010141080000703020028125140104200001c0c0800a004050382e80000703020028130480104200001db40302002801014108000070302002801015f204200001c0c080cb028050403680000001c0c09c1c02801041c0001c87080b002801014108
  | 8, 2, 12 => 0x70800a004050402e0da00001c0c08013004050c8108000003280c0800a00405039c000002201c0c0800a09810700007030203e40a01426042000030200280101439764108000070800a00405104100ba00001cf60302002859014108000ca01c3e0800a00405042000000070301d0800a004107000070302002812004101f600001c0c0800a004050424b800007030209280a0040504200001c0c080fc028050403680000001c0c0800a41001041c00000070800a01473040367
  | 8, 2, 13 => 0x72182002801014100ba00001c0c02801014415901080012001c0c0800a0040504200001c0c080d0028010141080000703020004050c8101f60000002201c0c028011041070011401c0c0800a0480104200001c0c3e40a004051041080000003020004050c839041c000000703015028010141070000703087080060040504200001c750800a004051cc108000070300a004051063a04200001c0c08145004050c8108000cf030200280101439042000930070302002801014108
  | 8, 2, 14 => 0x70800a00801014100ba000030203f00a004050e41080011401c0c080010143204200001c0c0a8200280101410800000338070800a00405041c000002002801014730e41070000c37c20028010143904200001c0c0f01c0280101410800007032150800a0480104200001c0c0800a61001014108000070800a514010147304200001c2002813004051cc1080000703020004f0014320420002b807030202bc010141080000703020028050400e0da0000302032c0a004050e4108
  | 8, 2, 15 => 0x11401c20028010147304200001c0c08001014327881080000703020028f5014100da00001c0c0800a004050416180005501c0c028010144104200001c20028013c0051cc1080000001c0c0a81c02805041c000000703020028d3014107000ae01c0c0700a004050420071d40c0800a004050400e900007030200281200441042000154070302002805098108000070800a004051cc101f600001c0c32c0a168010141080000001ccf0800a004050b9c00000070800f004050402e7
  | 8, 3, 0 => 0x70301c02801014260420002b82201c0c0800a0041080007c01c0c0806f0040504200001c0c0800f028010141080000703020004050c8100da00001d4103020028010141080000c0800a004050e41003a00001e4d030200280101410800007030860800a0480104200001c0c0800101432104108000073d82002801014100ba000088070303c0800a004108000070302002801014101ca00001c0c0800a0481f004108000551f007030200280101600032807030201fc01014108
  | 8, 3, 1 => 0x16c01c0c0800a0040504200003020028f5004050e41080005501c0c080f90280101600001c0c081a4028120041080000001c20028010140e0b9c0001c0c9382002801014108000070302002801014103ba0003280703020008010141080000703020008013080504200001c200280101473040368000071d40c0800a014100da00001c0c21820004050c8108000070800a0040510473042000000070302002859014107000070302002802048010420000005501c0c0700a004057
  | 8, 3, 2 => 0xc0801c028010141003a00001c0c0800a014101f43680024f01c0c0800a00405042000298070302002805040368000070800a514014ec050420000000c0800a01439040367000ca01c0c0f40a0040504200001c860800a004051cc10800007030870700a0040504200001c0c0800a51405040368000070302002813014100da00001cf6030200281200410800000138070800a00405041c0000055088070302002801700007030200080101432042000088070302002801098108
  | 8, 3, 3 => 0x30d10280101439041c0001c420301c028010141080011401c0c0800a014100da00000007030200280114c1070007c01c3c0800a0040504200008807030870800a00410800000250070302002805041c001d40c0800a004050e4108000070542002801014100ba000000070302000805098107000073d80c080010143204200001e510302002801014108000070800a008010147304200001c0c0800a01426940108000ca01c0c0800a2dc050420005d8070302002801014108
  | 8, 3, 4 => 0xc0800a004050e4101f6000328070300a004051041080000703020028050992a04200001c0c02801308051041080025301c0c0800a0040504200001c0c0800a014260c81080000c0800a514010143904200001cf60800a004051cc1080000703020008010149804200001e5203020028010141080000c0800a04c010143904200001c0c0a81c028010141080000001c0c0080101441041c0001c0c0700a004050402e8000ca01c0c0800a0142604200001c0c56c2000801014108
  | 8, 3, 5 => 0x703020008010141072e0000000703020234010141070000703020028010161304200001c0c0800a01441040368
  | 9, 0, 0 => 0x1c0c0800a004050407d80000c0800a004050e410701c0c0800a5140101410801c0c0800a04c0101410801c75030200280101410800007030200280504036701c0c0800a3d40101410801c0c0800a004050400e801c0c080fc02801014108000070800a004051cc10701c0c37c200280101410801c0c080cb028010141080000703020004050c810701ccf030200280101410800007030200281200410701c0c0801c02801014108
  | 9, 0, 1 => 0x32807030200280101410801c0c0800a004c20141080000703020008010141071540703020028010141080002201c0c0800a00410701c0c080f902801014108000070301c028010141071f007030200280101410801c0c0800a0040504064801cf6030200280101410801c0c0800a0080101410801c0c218200280101410801c0c0800a0040504036801c0c0800a0040510410845007030200280101410801c0c0800a004f0014108
  | 9, 0, 2 => 0x70800a004050402e701c0c0800a0045701410801c0c0800a0040901410801c0c0800a004050e410801c0c0800a004051cc10837407030200280101410801c0c0800a004050402e801c42030200280101410801c0c21c20028010141080005501c0c0800a00405701c0c0800a004050981082b807030200280101410801c0c0f02002801014108000070300a0040510410700007030200280509810701c0c0800a004050c8108
  | 10, 0, 0 => 0x70302002801014107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0xffff000000003ffffffff00000fc00e38fe03e000000000fe00fe38c000cd9b373332b332cd6da0000fff00000000000000000000000fff000003fc003fc000000fc0000000000003fc003f0000003f0000f1e3dbc3c33c3cf1b6cffff000cd9b340000000000000
  | 0, 1 => 0xfc00ffffe03e003fc003ffe38fffff000000000000000000000003f0000f1e3dbfc003fc0000000000fff000003ffffc000ffff00000000f1e003fc003fc0f180cfc00e38fe03e003fc003ffe38f03f0000000003c3c33c3c00000ffff000fdfbfc0000000000000
  | 0, 2 => 0xfc00fff0000000000000000000fffffff000003ffffffff000000000ffffffc03fc003fc0ffc0f0000000000003ffc03ffc000000000e00fe000000000000fe00fe3fc000fdfbfff3f3bf3efdffe0000000000003ffffc000fdff0ffffffffffffc0000000000000
  | 0, 3 => 0x3f3f38000fdff0ffff00000000000000000000000000000000003ffffc000cd6d00000000000003fc003fc000000fffffff0000000000000000000fc00fff00000003fc003f000000000000cd9803fc003fc0cd40a0000fc0fffc000000000000000
  | 0, 4 => 0xe38c000cd9b37ff32bff2cd6dafc0ffff0e1c243c3cc3c30e49303f0000f1e3d800000000000000000ffffffffffffffffffffff03f0000000003c3c33c3cf1b60ffff000cd9b37ffffffffcd6da03f0000000003fffffffc000000000fc0fffc03fc003fc0ffc0f
  | 0, 5 => 0xfc00e38fe03e000000000000000000fff00000000000000000000000000000003fc003fc00000003f0fffffffd80000000000000fc0000000000003fc003f0000003f0000f1e3dbffc33ffcf1b6cffff000fffffc03ffc03ffffff03f0000f1e3dbfffffc3cfdffc
  | 0, 6 => 0x3f0000fdfbd8000000000000003f0000f1e3d80000000000000ffff000cd9b373332b332cd6da03f0000000003ffc33ffc00000ffff000000003fc003fc00000003ff1c701fc1ffc03ffc001c700000ffff003c000000000000000000e00fe03c003c0003cfe30f
  | 0, 7 => 0xffff000000003ffffc000000000000fff000003ffffc000000000000fc0fffc03fc003fc0000000000000000003ffffc000000000000fc0000003fc003fc0ffc000000000cd9b37fc003fc0cd6da0000ffffffffc00000000fffff03f0000000003fffffc3c00000
  | 0, 8 => 0xe3fc000fdfbff3332b332cd6da0000000000003ffffffc0000000000fff3264cbfffffffffffffffffffffffffc03ffc03ffffff0000ffffffc00000000000000003f0ffff1e3dbfffffc3cffffcffff03f0003fc03ffc03f003f0fc0f03ff1e027c03cfc03f189c
  | 0, 9 => 0xffff000fdfbffc3c33c3cf1b6cffff000ffffffffffffffffffffffffffcd9b3400000000000000000fff000003ffffffc0ffff003f0000c18313c3c33c3cc1248e3fc000fdfbfffff3bffefdffe0000000f003c003c0003cf030c0000e00fe03c000000000fe00f
  | 0, 10 => 0xf003c003c0003cf030cffffe38fe03e000000000000000000000000003ffffffffffffffc00ff8ffffe000000000000001c03fff0204000c0c40c102001000003f0003fffc003fc0003f00000e38fe03c003fc003cfe38fffff0000000000000000000000
  | 0, 11 => 0xfc0f0000e1c24000003c300003ffff000fdfbfffffffffffdffee3fc000fdfbfc0000000000000ffff000000003fffffffffdff0fc00000cc032003fc003fcc28a0000fc0fffc0000000000fe00f0000000f003c3c3c3003cf1b6cffff00000000003fc003f00000
  | 0, 12 => 0x3f0000f1e3dbffffc000cd6d003ffe38fe03e3fc03ffc0fe38f0000fff00000003fc0000fe380fc00e38fe03e000000000000000000fff00000000003fff0000ffc00fff000003ffffc03fffff0ffffffffffffc00000000000000000000cd9803fc003fc0cd40a
  | 0, 13 => 0xfc00e3800000003fc003ffe380fc00000cc032003fc003fcc28a0000fff020403fffffffffffffe38c000cd9b37fffff332cd6da03f0fffffffdbfffffffcfffff03f0ffff1e3dbffffc000ffff0000000000000333328000cd6d0ffff000cd9b3403ffc03fcd6da
  | 0, 14 => 0xfffffffffffffffff0000003ffe07fe001c0003c000fe07f0000ffffffc03ffffffc0fffff03f0000f1e3dbfffffc3cffffcffff000fffffc00003fff0000ffc00ffffe03e00000000000000ff8c000cd9b3733feb33fcd6dafc001c701fc1c03fc003f01c70
  | 0, 15 => 0xfc00e38fe03e003fc003f00000ffff000fdfbffffffffff000000000fc0fffc000000000000000fffffff000003ffffffffffff003f0000000003fc003fc000000fc00fffffffe00000000000000e3fc000fdfbfffffffffffffff0000000f003c003fc003ffe38f
  | 1, 0 => 0xffffffffffffffc003fc0ffc0f03f0fc0ffffdbffc33ffcfff6ffc00000fc03e003fc003ffc38e0000fff000003fc00000000000fc0ffff0e1c27fffffffffffff0000fff000003ffffc000cd6d00000fc0000003fc003fc00000003f0ffff1e3d80000000000000
  | 1, 1 => 0xfc0ffffc3ffc03ffcfff0f03f0000f1e3dbc3c33c3cc1248fc00e00fe000003fc003ffe00ffc0000000000003fc003f0000003f0fc0ffffd80000000000000ffff000cd9b37c3c33c3cc1248fc00000000003fffc3fff0000003ff000cd9b37fc03ffc0cd6da
  | 1, 2 => 0x3ffe3801fc1c03fc3fc0fe3800000000ffffffffffc0000000f0000e00fe000003c0003cfe00f03f0000f1e3dbffffffffffffffc00fff3264c803fc003f32925fc00e3800000003fc003f00000fffffc0fffc000000000000000fc0f0000e1c27c3c303c3f1b63
  | 1, 3 => 0xfc00ff8ffffe003fc003ffe38ffc0ffff0e1c24000003c302003ffff000cd9b37ffffc000cd6d0e38c000cd9b37f3f3b332fdffaffffffffffffc03fc003f00000fc00000cd9b3403fc003fcd6da03f0000c18313c3c33c3cf1b6803ffffffffffffc03ffc0fffff
  | 1, 4 => 0x3f0000f1e3d83c3cc3c30e493ffff000f1e3dbffffffff000000000fff3264cbfc003fc03292503f0000fdfbdbfffffffcfdffe03f0000f1e3d80000000000000000f1c7f01fc43fc0c3fcf071c03f0000f1e3dbfffffc3cf1b6c03f0000000003f3f3bc3cfdff0
  | 1, 5 => 0xfc00000f003c003fc003ff030cffff000f1e3dbfffffffff1b6c0000ffff003c3ffffc03cffffc0000fc0fffc0003ffc03f003f0ffff1ff01fc3ffc3fffc301cf003f0fffffffffc3c33c3cfffff0000000fdfbfc00000000fdffe03ff1c701fc1c03fc003ffe38f
  | 1, 6 => 0x3f0000f1e3dbc3c33c3c00000fc00e38fe03e3fc03ffc001c70000000000000000000000000000000000fdf803fc003fc0fdc0e0000fff00000003fc0000000000000e00fe0003fc003fc0fe00f03f0fff0e1c27c3c33c3c0e4930000fff000003fc000000ffc00
  | 1, 7 => 0xfffffc00003fffc00003fffc0003f0000f1e3dbf3ffbc3cfdffcffff00000000000000000fffff0000fff000003fc003fc0ffc00ffff000cd9b3400000000000000000fff000003ffffc03cffff003f0fff000003fffffc3cffff00000000000003ffffc000cd6d0
  | 1, 8 => 0xf003c3f3f3803cfdffc03f0000f1e3dbf3f38000fdff0fc0000000000003fc003f00000fc00000000003ffffffff0000003f0000c18313fffffc3ccd6d80000000000003c3c30000f1b60ffffffffffffffc003fc000000fc0ffff0e1c240000000000000
  | 1, 9 => 0xfffffffffffffffffc000ffff00000fff000003fffffffffffffffff000fdfbfff3f3bf3efdffee3fc000cd9b37f3f3bf3ecd6daffffffffffffc03fc003ffe38ffffffffffffffffffffff00000000000000000003c0003c000000000fff3264c80000000032925
  | 1, 10 => 0x3ffffc000ffff0ff8c000cd9b340000000000000fff0000f1e3dbc3ff3c3ff1b6c000000000000003c0003c0000003f0000f1e3dbc0003c00f180c03ff000f1e3dbffc3fffcf1b6c0000ffffffffffc003fc0ffffffc00ffffffffc03fc003ffffff
  | 1, 11 => 0xfc00ff8ffffe3fffc3ffffff8fe38c000cd9b3733feb332cd6daffffe38fe03e3fffffffffe38fffff000ffffff3332bfffcd6dfffff000fffffc0000003f0000fffff000fdfbffffffffffcd6da03ff1c7fffffffc03ffc001c7f0000fff000003ffffc03ffffff
  | 1, 12 => 0xfc00e38fe000003fc003ffe38f0000e00ff9803fc003fc0ff40fff8c000cd9b37fffff33fcd6da03f0000ffffdbc3c33ffcf1b6fe3fcffffdfbffffffff3effffee3fc000cd9b340000000000000e000e00fe03e003f0003efe38f0000000fffffffffffffffffff
  | 1, 13 => 0x3ff000000003fc03ffc000000ffff000fffffc000000000000003f0000f1e3dbc3c33c3cfffff03fffff33fcdffc03ffc033d75e38c000fd9bf733f2b33efd7de03f0000f1e3d800003c3c0000c03f0000f1e3dbfffffffff1b6cfc0ffff0000003c3cc3c30e490
  | 1, 14 => 0xe38c000cd9b37ffffffffffffffc00ffffe03e3ffffc03ffffff0000e3800000003fc0000fe38003fffff0ffc3ffc03ffc00fcf303f0fc0ffffdbfc003fc0ffc0f03ff1c701fc1ffffffffffffffffffe00fe0003fffffffffe00f0000000f1e003c0003c00f180c
  | 1, 15 => 0xffffffffc0000000000000fc00ffffe67e803fc003ffebaffc0fffffe1fe403fc003ffe38f0000fc0000003fc000000ffc00ffff000000003fffffffffffff0000fff000003ffffffffffff0fff0e38ffe3fbc3ff3c3fffbefffffffffffffc000000000000f
  | 2, 0 => 0x3ff1c7f1ffdfffc3fffcf1f7c03f000001e01bc0033c0001860fc00e38fe03e003fc003ffe380e38c000fdfb37f332bf32fdedeffffe38000003fffffffffe380e3fc000fdfbffffffff3efdffe03ff1c701fc1ffc03ffc000000e38c000ffff373332bff2cd6df
  | 2, 1 => 0xff8c000fd9bf733feb33ffd7defc00e38cc032003fc003ffe38affff00000000003ffc03f00000e3fc000fdfbfff0003f00fdc0e03f0000f1e3d803c0003cf030cffffffffe03e00000000000000ffff000cd9b37ff32bff2cd6dafffc000fdfbfff3ffbf3ffdffe
  | 2, 2 => 0xe38c000cd9b3733feb33fff7dfe38c000cd9b37ffffffffcd6dafc00e38f003c003fc003ffe38cfffffc0fffc03ffffffffffc0fffff000000003ffffffc00000003fffff01fc1ffc03ffc001c70fc00e38fe03e003fc003fcc28a03f0fc0ffffdbc3c33c3cf1b6c
  | 2, 3 => 0x3ff00001fc1ffc03ffc001c700073fff3264c8cc014cc032925fc00fff0e00203c3cc0030e493e38c000cd9b373332b332cd6daffff000fdfb37fffffffffdedefc00e38fe03e3fffffffffffff000000000000003fc003ffe38f0000000fdf803f3f3bf00fdffe
  | 2, 4 => 0xffff000fdfbff3332b332cd6da0000fff000003f3f38000fdff0fc00000f003c003fc003f000001c03fff020400cccd4ccd3292503f0000f1e3dbfffffc3cffffc000000000000003ffc03f003f0fc0ffff0e1c24003c00030e083ffff000000003fffffffff1b60
  | 2, 5 => 0x333fe8000cd6d003f0000f1e3dbc3c33ffff1b6f03f0000f1e3dbc3ff3c3fffbef0000000f1e003fc003fc000000fc0f0000c18243c3cc3c30c492fc00e380e0020003c00030e083e3fc000000003f3f3bf3e00000ffff000cd9b3733fff33fcd6da
  | 2, 6 => 0xe3fc000000003f3f3bf3efdff003f0000f1e3dbc3c30000f1b600000fc0fffffffc003fc0ffc0fffff000cd9b3403fc003fcc28afffffff020403ffffffff0200103ff1c7000003fc03ffc001c70ff8c000cd9b373332b332cd6da000f1c7001c043c00c3c000410
  | 2, 7 => 0xfc00e00fe000003fc003f000000000000fdf803f0003f00fdc0ee3fc000fdfbfc03f0003efc38ee38c000cd9b3733fff33fcd7fa0000fff000003c3c30000f1b6003f0000000003c3c33c3c00000fc00e0000000003fc003ffe000ffff000fffffc0000000000000
  | 2, 8 => 0x3f0ffff1e3dbc3c33c3cf1b6cfc0fe3ffe03e403fcc03ffe39ffffffffffffffc3c33c3cf1b6cfc00fffffffe3fffffffffffff03ff000f1ffdfc3c33ffcf1b6ce38c000cd9b37fffffff2cd6da0000fffffffffffffc000fffff0000fff00000000000000ffff0
  | 2, 9 => 0xcd9803ffffffc0cd6da0000fff0204000000000002001fc00fc0fffc0003fc003f00000fffffc0ffff37ffffffffffedfffff000cd9b37fffffffffffffffff000cd9b3733feb33fcd6da03f0000f1e3dbc0003c00000000000fff3264c8cccd4ccd32925
  | 2, 10 => 0xfc00000f0000003fc003ff000ce38c000cd9b37fffff332ffffa0000fc0ffffdbfc003fc0fff6f03f0000fdfbdbffc33ffcfdf6ee3fc000fdfbfff3f38000fdff0fc000000000000000000000000e3ff000cdff3f3332bff2cd6dae38c000cd9b37f3f3bf3efdffe
  | 2, 11 => 0xe3fc000cd9b37fff3bffecd6da0000fff000003ffffffc0ffffffffffff3267fc03ffc03f32bf500000000000003c3cc3c30e493fc00fc0fffc03fffc3fffffc0f0000000f003c003c0003cf030c03ff00700001ffc03ffc001c70fc00e38ffe3f803fc003fffbef
  | 2, 12 => 0xfc00e38fe03e003fc0000fe38fe3ff000cd9b37ff33fff2cd6da03f0000f1e3d8000000000000003f00000003d803c3003c00360ffff000000003ffc33ffc000000000fff000003fffffc3cffffcffff000f1e3d80000000000000ffff000fffffffc003fff0000f
  | 2, 13 => 0x3f0000f1e3d800000000f1b6c00000000000000000000000000ff8f000cd9b373f3ef3f3cd6daffff000f003c3fffffffff030c03f0000f1e3dbc3fffc3ff1bfce3fc000cd9bff33f3b33ecd7fafc00ffffe1fe403fc003ffe79fffff0000003fc03ffc03f003f0
  | 2, 14 => 0xffff000cd9bff3332b33fcd6daffffe38fe03e3ffffffff0000003ff1c701fc1ffc003fc001c001c03fff0204000000000000000ffff000fffffc00003fc00000fe38c000cd9b373332bfffcd6dfe38c000fdfbff3332b332fdffe000000000000000000000fffff
  | 2, 15 => 0xfc0ffff0e1c24003cc0030e493fc0ffff0e1c24000003c30e493ff8c000cd9b37fffebfffcd6da1c03fff3264c80c0c40c132925fc0ffff0e1c243c3cc0000e490fc0000000000003fc003ffe38ffc00ffffffffc03fc003ffe38f03ff00001fc1c00003fc000000
  | 3, 0 => 0xffff0000003d803ffc03f003600000000000003ffffc000ffff00000ff8ffffe3fc003fc0fff8fffffffffffffc00000000fe00ffc00e38fe03e003fc003ffe00fffff000cd9b37fc003fc0cd40afc0ffff0e1c243c0003c00e403fc00e3ffe03fc03fc003ffe3ff
  | 3, 1 => 0xfff000003ffffffc0ffff00000fff000003ffffc03fffff0fc00e38fe03e003ffc03ffe3ff03ff00001e01bfc03ffc00186003f0000f1e3dbfffffffcf1b6c0000ffffffffffc03ffc0fffff0000fff000003fc03c00001c700000ffffffccbfc003fc0ffd2f
  | 3, 2 => 0xfff000003ffffc3c3ffff3fc00e00fe032003fc003ffe28f03ff1c001fc03fc03ffc001c00e3fc000fdfbfff3f3bf3e0000003f0ffff3e7dbc3c33c3cf3b6dfc00ffffe03e003fc003ffffff03fffc7fffc1ffc03ffc001c70fc00fffffffe003fc003ffe38f
  | 3, 3 => 0x3fc00000000003f0e00ffe3dbc3c33c3cffb6f03ff1c701fc1ffc03ffc0ffffffc00e38fffffc03fc003ffe38fffff000cd9b37f3f3bf3ecd6da0000fff000003ffffc000fffff0000000000003ffffffff0000000001c701fc1c0000000001c70
  | 3, 4 => 0xfc0f03f000024003cc0030009003f01c001fc1bfc033fc001c600000ffffffffc00000000ffc0ffffce38fffbfff3ffbf3ffffffe000000fc03e003f0003efc38e0000ffffffffffc003fc0ffc0f03ff1c701fc1fffffffff01ff0ffff000ffffff3332b332cd6da
  | 3, 5 => 0x3f0fc0fffc03ffc33ffcffc0fff8c000ff9bf73332b33fcd6dfffffffffffffc00000000ffffffffc000cd9b37f3ffbf3fcd6daffff000000003ffffc03f00000e3fc000cdfb3ff333bf32cdefaffff0380003e003ffc03f003800000ffffffffc00000000fe38f
  | 3, 6 => 0xfc00000cc0323ffffc03fcd6da03f0000f1e3dbffffc00000000e3fc000cd9b37ffffff3ecd6dafffffff000003ffffc000ffff0fc00ff8ffffe003fc003ffff8f0000fff3264c8000000000000003fffff01fc1fffffffc0ffff000001c7000003fc03c00001c70
  | 3, 7 => 0x3f0000f1e3dbffc33ffcfff6fffff0000003fc0000003f00000fffffffffffffffffffffcd6daffff000fffffc0000003f0000f0000e38f003c003fc003cfe38cffff000cd9b373332bfffcd6daffff000cd9b37fffffffffdffafc0f0000000003c3cc3c300000
  | 3, 8 => 0xffffffffffffff3f3bf3efdffeffff000000003ffffffff003f003f0000f1e3dbffc3fffcf1f7c03f0fc0f1e3dbffc33c3cfff6ce38c000cd9b37ff32bff2ffedfe3fc000fdfbff3332bf3ecd6deffff00000033403ffc03f002d003f0000f1e3d803c0003c00000
  | 3, 9 => 0xffff000fd9bf7fffffffffd7de03f0000f1e3dbc3c33c3cf1b6cffffe38ff9bf7ffffffffff7df1c03fff020403ffffffffffffffc000000000000000000000000e38c000fd9bf400000000000000000fc0fffc03fffffffffffff0000000000003fc003fc0ffc0f
  | 3, 10 => 0xe38c000ffffff3332b332cd6dfffff000000003c3ff3c3f0000000000000000000000000000000e38c000cd9b373f3ef3f3cf6dbfc00e00fe000000000000fe00f03ff00700001c0003c00000070ffffe38fe03e003fc003ffe38f0000fc0fffc03fc003fc0fffff
  | 3, 11 => 0x1c73fff026408cc0d4cc1028210000fc0fffc03fc03ffc0ffc7f03f0000f1e3dbc3ff3c3cf1b6c0000000f1e3d803c0003cf1b6cffff1c701fc1fffffffff01c7003ff000019817fc03ffc0014500000000f1e3d800000000f1b6cffff000000003fffc3fff00000
  | 3, 12 => 0x3f0000ffffffc3c33c3cf1b6ffc0ffff0e1c27fc3cffc30e493fc0000000000003fc003ff0300ffff000000003ffffffff01c7003fffc7fffc1ffc03ffc0ffc7f00001c001fc03fc003fc001c00fc00e38fe03e003fc003ffffffffff000000003c3c33c3c00000
  | 3, 13 => 0xfc0ffff0e1c243c3cc3c300000fffffc0fffc03fc003fc0ffc0fffff03f00000003ffc03f003f00000000000003fc03ffc001c700000000000003fc003fc0ffc0ffc00e3ffe03e003ffc03ffe3ffffffffffffc000000000000000ffff000cd9b37fffff332cd6da
  | 3, 14 => 0xfc00e00fe03c003fc003ffe30f0000fff000003ffffc000ffff0fc00000000003ffffc03f000000000fff0e1c24000000000e4930000000000003c3c33c3cf1b6c0000e38fe03e000000000fe38fe38c000cd9b373332b332fffffe38c000cd9b3733f2b33ecd6da
  | 3, 15 => 0xfc7fffc03fc03ffc0ffc7fe000000fc03e3f3f3803efdffe0000fff00000000000000ffff0000000000000000003fff0000fe38c000cd9b37ff33fff2cdefa000003f0003fc00000000003f0fc00ff8ffffe3fc003fc0ffc0f03ff1ff01fffffc03ffc001ff0
  | 4, 0 => 0xfc00e38fe03e003fc003ff030cffff000fffffc00003c3c0000cffffffff1e3d80000000000000fffffffcd9b37ffffffffffffa03f00000000000000000000000ffff000fffffc00003fff000000000ffffffc03fc003fc0fffffffff03f0003fc03ffc03f00000
  | 4, 1 => 0x3f0e38f1e3dbc3ff3c3cffbec0000fc7fffc1ffc003fc0ffc7f0000ffffffffc03ffc03ffffff03f0000f1e3dbc0033c00018600000000000003ffffffffffff00000ffffffc27fc003fc0ffc9f0000fc0cd9803fc003fc0ffc0a00001c001fc03fc003fc001c00
  | 4, 2 => 0xfffffc000000000000f0000fc0fffc03fc003fc0cd40ae3fcfc0fffffffff3bffefffff0000000000003c3c3003cf1b60ffffffffffffffc03ffc001c7003ff1c701fc1c00000000000000000fc0fffc0000000000ffc0ffc00e38fe03e003c0003cfe30f
  | 4, 3 => 0xfff0e38ffe3f803fc003ffe38ffffffffffffffc3c33c3c00000fff0ff8fffffbffff3ffffffefffff00000000000003fff00000fc00e38fe03e003fc0000fe380ffff03f0003fc03fc003f00380fffffff0003fc03ffc03f003f0ff8f000cf9f373332b3f3cd6db
  | 4, 4 => 0xffff03f0003fc0000000000000fc00e38fe03e003c0003cf030cfc00e38fe03e3fffc3ffffe38ffc00e38fe03e3c3ff003fffbef0000ffffe0003ffffc000fffffffffffffffffc03c0003cf030cfffffc0000003ffffffffffc00ffff000f1e3dbc3c33c3cf1b6c
  | 4, 5 => 0xfffffffffffffffffffffffc0ffc00000fe03e00000003f0000ffc00ff8fe03e3fffc003ffff8f0000e38fe000003fc0000fe38ffffffffffffffffffc00000000fffffc0ffffdbfffffffffff6fffffff8ffffe3fffffffffff8f0000fff0000003c3cc0000e490
  | 4, 6 => 0xfc00e38ffe3e3c3fc3c3fffb8ffffffffffffffc3c30000f1b60fffffc0fffc03ffffffff00000fff0fffffe3fbfffffc3ffffff0000000fffc0000003fc00000fffffffff1e3dbffffffffffffcffffffffffffffc000000ffc00ffffffffffffffffffffffe38f
  | 4, 7 => 0xffffffffffc03fffffffffffff0000ffffffc03ffffc000ffff0fff0000000003c3ff3c3f00000ffff000f1e003fffffffff180cffffffffffffffffffc3cffffcfc000380003e003fc003f00380fffffffffffffc3ff3c3fffbefffffffffffffc03fc0000fe380
  | 4, 8 => 0xffff1e003fffffc00ffffc000003f00000003ffc000003f0fffffffffffffffffc03ffffff0000fc0fffc03ffffffc0ffc0ffffffffffffffc0003c00f180c0000fc0fffc03ffc33fc0fff6ffff0e38ffe3fbc3c33c3cf1b6cfffffffffffffffc33ffcfff6f
  | 4, 9 => 0xffffffffe03e3fffffffffffff0000ff8fffc03fffc3fc0fff8ffc00e38fe03e3ffffc03ffe38fffffe38ffe3fbffffffffffbeffff0e38ffe3f80000000000000fff0e38fe03e3c3ff3c3ffe38fffffffffffffffffc3ffffff8ffffffffffffffffffffffffff0
  | 4, 10 => 0xffffffffffffffffffffff1b6cfc00ffffe03e3ffffc000ffff0fffffffffffffffffffc0fffff0000fc00e1c003c0003c00e403
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff924ab5683ffffffff5600ffc90e38fe03e157fc157ffe38fe38c249cd9b373332b332cd6dadb6fffffffd7eaaabea80a9ff0db6fffffffd7fffffffd7ffffffc90820aa028157fc157f5600f27f0492f1e3dbc3c33c3cf1b6cffffb6defdfb6aaabeaa8896d0
  | 0, 1 => 0xfedaffffeabffffffd57ffffffffff924ab5682aaabeaa8000006ff5d92fbf7dbffd73ffff7b6f924afff54a97fffffc000ffff04925d80fbf403fd543fd7f780ffc90e38fe03e157fc157ffe38f27f0000a14283c3c33c3c5000cffffffffffffeaaabeaa8a9ff0
  | 0, 2 => 0xfedaffffeabfeaaabc028a9ff0ffffffffffffffffffffffffffdb6fffffffd7fffffffd7fffff6db5900ab5683ffd43fff5600f4800e00fe000155541557fe00fe7fc6dbfdfbfff3f3bf3efdffe924afff54a97fffffc000ffff0ffffffffffffeaaabeaa8a9ff0
  | 0, 3 => 0x82486db54a97ff3f38000fdff0ffffffffffffeaaabeaa8a9ff0924ab6d448937ffffc000df6d04925900ab5403fd543fd75600fffffffffffffeaaabeaa8a9ff0fedaffffeabffffffd57ffffffdb6fb6defdd37ffffffd7df6df4925fc0fffc03fd543fd7ffc0f
  | 0, 4 => 0xebadb49efdf37ff76bff7df6dfd80fb6d0e1c243c3cc3c30e4936ff5d92fbf7daaa832aa8a1b6000006db54a97d55541557fffff27f0492f1e3dbc3c33c3cf1b6cffffb6defdfb7ffffffffdf6dfffff924ab5683ffffffff5600f4925fc0fffc03fd543fd7ffc0f
  | 0, 5 => 0xfc90e38fe03e157fc157ffe38f924afff54a97eaaabc000a9ff0db6f924ab5403ffffffd75600fffffffffffffeaaabeaa8a9ff0feda924aa0283ffffd57f5600f6ff5d92fbf7dbffd73ffff7b6f24900000002800000002800000b7faffff5ebfffffffc3cffffc
  | 0, 6 => 0xffffffffffffeaaabeaa8a9ff027f0492f1e3da82832828a1b60ffffb6defdfb7bbbbfbbacd6da6ff5900ab5683ffd73fff5600fffff924ab5683ffffffff5600f036f1c701fc1ea803ea8001c70b6daffff4abfeaaabc028a9ff06c90e10fe03c157d4157ffe30f
  | 0, 7 => 0xffff924ab5683ffffeaa856000924afff54a97fffffc000ffff04925fc0fffc03fd543fd7ffc0f924a924000003ffffc000560004925fc0fffc03fd543fd7ffc0f4925b49efdd37fd543fd7df6df00006db54a97c00000000a9ff0b7fa924a14283fffffc3c5600c
  | 0, 8 => 0xe7fc6dbfdfbffb3b3bb3aedffadb6f924ab5403ffffffd75600f0000492102049555415577692fb6da6ff54abfc02abc028a9ff0db6fffffffd7eaaabea80a9ff0b7faffff5ebfffffffc3cffffcb6da03f0003fc02abc028003f0912a4adf1e027c168fc14f189c
  | 0, 9 => 0xfffffffffffffebebfebcf9ffc6db5000ab568155543fff5600fffffffffffffeaaabeaa8a9ff0db6fffffffd7fffffffd7fffff27f0000e1c393c3c33c3cd124ceffdfdbfffffffff7bffffffff6c90c10fa03c157d4157ff630f6c90e10fe03c157d4157ffe30f
  | 0, 10 => 0x2490410f003c143c0143cf030cfffff3cff57e2aaabeaa8a83800000000000001555415575600ffdb5ff8ffffe2aaa82aa8a9f8018039240204000c0c40c102001492591bab557ffd543fd7563fffc90e38fe03e157fc157ffe38fffff924ab5683ffffffff5600f
  | 0, 11 => 0x48050000a1400000003c300003ffffffffffffffffffffffffffe7fc6dbfdfbfea2a3aa28a9ff0fffffffffffffffffffffffffffc90a28ee03a157fc157fde28f4925fc0fffc03fd543fd7ffc0f26d0492f0a3dbc3c3143cf1b6cffff924ab5683ffffffff5600f
  | 0, 12 => 0xb7faffff5ebffffffe828ffff0036f71c555562a803ea80a8380924afff54a97fffffc000ffff0fc90e38fe03e002a80028a8380924afff54a97eaaabd557a9ffffedaffffeabffffffd57ffffffffffffffffffffffffffffffff4925b40efdc03fd543fd7df40f
  | 0, 13 => 0xfc90e38fe03e157fc157ffe38ffedab6dee8bb7ffffd57fdf6df0000000000001555415575600ff3ceb6dcd9b37fffff332df6daffffffffffffffffffffffffffb7faffff5ebffffffe828ffff082486db54a97fb3b38000edff0b6da26d448bb402abc028896d0
  | 0, 14 => 0x6db54a97d55541557fffff4a4ae07fe001d5557d557fe07fdb6fffffffd7fffffffd7fffffa7f86dbf5ebfff7f7bc3cffffc6db5000ab568000003fff0000ffedaffffeabfeaaabc028a9ff0ff9ca69ef9bb777feb77fdf6dffc908e3aaaa9d57fc157f57c7f
  | 0, 15 => 0xfc90e38fe03e157fc157ffe38fffffffffffffffffffffffffff4925fc0fffc02a8002a80a9c00ffffffffffffffffffffffffff6ff5900ab5683ffd73fff5600fffffffffffffeaaabeaa8a9ff0e7fc6dbfdfbfff7f7bf7ffffff2490410f003c157d4157ff630f
  | 1, 0 => 0xffffffffffffffffffffffffff6ff5fd2ffffdbffd73ffffff6ffc90e38fe03e157fc157ffe38f924afff54a97fffffc000ffff0d80fb6d0e1c257d7cd7d75e49f924afff54a97fffffc000ffff04925fc0fffc03fd543fd7ffc0fb7faffff5ebfeaaabe828a9ff0
  | 1, 1 => 0x6db5fd0ffffc3ffd43ffffff0f27f0492f1e3dbc3c33c3cf1b6cfc90e20fe028157fc157ffe00ffdb5920ab5683fffc3fff5600f6ff5fd2ffffdaaa832aa8a9f60ffffb6defdfb7ebebfebcd96dcfdb5920ab5683fffc3fff5600f036f34d45dd36a803ea80896d0
  | 1, 2 => 0x9125e3855556157fc2a80fe380924a924000003ffffc000560006c90e00fe028157d4157ffe00f27f0492f1e3dbd7d73d7ff7b6ffc90cb2ba22c957fc157f7692ffc90e38fe03e157fc157ffe38ffffffe4fffe82aaabeaa8a9c004a454925ab55bc3c303c3f1b63
  | 1, 3 => 0xfdb5ff8ffffe3fffc3ffffff8f48050000a1400000003c300003ffffb6defdfb7ffffeaa8df6d0e3cc6dbddbb7ff3f3b332fdffafffffffffffffffffffffffffffc90a69ee8bb557fc157fdf6df27f0492f1e3dbc3c33c3cf1b6c036f7df55fd7ea803ea80a9ff0
  | 1, 4 => 0x27f0492f1e3da9697296ba7b63ffffdb6fbf7dbfffffffff7b6f4925d92bb744bfd543fd77692fffffffffffffffffffffffffffb7faffff5ebfeaaabe828a9ff0249f555f01fc56bc0d6bcf071cb7fadb6f1e3dbfffffc3cf7b6ca7f86dbf5ebfff3f3bc3cfdffc
  | 1, 5 => 0xfc90c30fa03c157fc157ff630fffffdb6fbf7dbfffffffff7b6fb6daffff4abffffffd43cffffc4925fc0fffc02a8002a80a9c00936f1ef01fc3ea82bea8001cf027f06dbf5ebffc3c33c3cf9ffc00006db54a97c00000000a9ff0036f1c701fc1ffd57ffd757c7f
  | 1, 6 => 0x27f0492f1e3dbc3c33c3cf1b6cfc90e38fe03e002a80028a8380924afff54a97eaaabc000a9ff04925fc0fffc03fd543fd7ffc0f924afff54a97fffffc000ffff04925f00ff5403fd543fd7fe00f27f0249a54aa7c3c33c3c5849c924afff54a97fffffc000ffff0
  | 1, 7 => 0x2490fc054aa83fd540028ffc00b7f8efbf5ebfff7ffbc3cffffcffff924ab5682aaabeaa800000db6fffffffd7fffffffd7fffffffffffffffffeaaabeaa8a9ff0b6daffff4abffffffd43cffffcb7faffff5ebfffffffc3cffffc924afff54a97fffffc000ffff0
  | 1, 8 => 0xa6d86dbf4abfff3f3943cfdffca7f86dbf5ebfff3f3a828fdff0ffff924ab5683ffffffff5600fffff924ab5683ffffffff5600fb7fab6de5cbb7fffffc3cdf6dc024049250a15bc3c30000f1b60ffffffffffffffffffffffffffd80fb6d0e1c242828c28008490
  | 1, 9 => 0xfffffffffffffffffeaa8ffff0924afff54a97fffffd557fffffffffffffffffffbfbffbefdffee7fc249eddbb7f3f3bf3edd6deffffffffffffffffffffffffffffffffffffffffffffffffffff6c90800aa028157d4157f5600f00004921020480000000020920
  | 1, 10 => 0x820824944893777768000df6d0ff9ca69ef9bb622aaa228896d0fff0cb2fbe3dbd7ff3d7ff7b6f2490000a0028143c0143c5000c27f0492f1e3dbc3c33c3cf1b6c27ff596f1f7dbebc3febcf1b6c4925fdbfffd7ffd543fd7ffffffc90efbfeabfd57fc157ffffff
  | 1, 11 => 0xfdb5ff8ffffe3fffc3ffffff8ff38ca69cd9b3777feb332df6dafffff3cff57e3fffffffffe38fefbd249efdfb73332bfffcd6df24900000002800000002800000ffffffffffffffffffffffffff036f1c701fc1ea803ea8001c70924afff54a97fffffd557fffff
  | 1, 12 => 0xfc90e38fe03e157fc157ffe38f4925f40ffdc03fd543fd7ff40fffdeb6def9bb7fffff77fdf6df6ff5492fbf7dbc3c33ffff1b6ff7feffffdfbffffffff3effffee7fc249eddbb6a2a3aa28896d0ec90e18fe03e157f4157ffe38f0000000000001555415575600f
  | 1, 13 => 0x36f104015402a803ea80000006db5000ab568000002aa80000027f0492f1e3dbc3c33c3cf1b6c036f5d711fc5ea803ea8021d70e79c659fd9bf773f2b73efd7de25b0000a1428000003c3c0000c27f0492f1e3dbd7d73d7ff7b6fd80fb6d0e1c243c3cc3c30e493
  | 1, 14 => 0xe38c249cd9b377776b777df6dffedaffffeabffffffd57ffffff9000e3854016157fc0000fe380036f3cf05fc3ea803ea8009cf06ff5fd2ffffdbffd73ffffff6f036f1c701fc1ffd57ffd757c7ffffff24ff5683fffffffffe00f0120480f1e003c1403c14f180c
  | 1, 15 => 0x6db54a97c00000000a9ff0fc90ebafe23e957fc157ffebaffc9ff7dfe1fe57ffcd7fffe79f0000fc054a803fd540000ffc00ffff924ab5683ffffffff5600f924afff54a97fffffd557ffffffff0ebaffe3fbd7ff3d7fffbefffffffffffffeaaabeaa8a9ff0
  | 2, 0 => 0x27ff5d7f1ffdfebc3febcf1f7c036008201e01a8003280001860fc90e38fe03e157fc157ffe38fe3ac6c9fdfb37f372bf36fdedefffff3cff57e3fffffffffe38ff7feffffdfbffffffff3effffe036f1c701fc1ea803ea8001c70ebad249efdf373332bff7cd6df
  | 2, 1 => 0xff9ce79ff9bf777feb77fff7dffc90e38fe03e157fc157ffe38fb6da02400028002abc02800000e7fc6dbfdfbfff3f3bf3efdffe27f0492f1e3dbc3c33c3cf1b6cffffffffffffeaaabeaa8a9ff0ffffb6defdfb7ffffffffdf6dffffcefbfffbfff7ffbf7ffffff
  | 2, 2 => 0xe38c249cd9b377776b777df6dfe38c249cd9b377776b777df6dffc90e38fe03e157fc157ffe38ffffffe4fffe83ffffffffffc0fffff924ab5683ffffffff5600f936ffff55fd7eaaabea80a9ff0fc90e38fe03e157fc157ffe38f6ff5fd2ffffdbebc33ebcf9f6c
  | 2, 3 => 0x12500001540000002a800000000635961064488801488020920d80ab6d0e08243c3cc1430e493eb8ca49ef9b377776b777df6dffffffedffffb7ffffffffffedffc90e38fe03e157fc157ffe38f0000000000001555415575600fc36c6dbfdf97ff3f3bf16fdffe
  | 2, 4 => 0xfffffffffffffbbbbfbbaedffa924afff54a97ffbfbc000fdff0fc90c30fa03c157fc157ff630f18039240204004c4c44c51200527f0492f1e3dbd7d73c3cf7b6c00000000000000000000000000d80fb6d0e1c243c3cc3c30e493ffffdb6fbf7dbfffffffff7b6f
  | 2, 5 => 0x9208a6944893777fe8000df6d027f0492f1e3dbc3c33d7ff1b6f27f0492f1e3dbd7d73d7ff7b6f4925d80fbf403fd543fd7f780fd80fb6d0e1c243c3cc3c30e493d800a280e0020143c01430e083e7fc000a95283f3f3bf3e5400ef7de26dcd9bb733bbf33acd6da
  | 2, 6 => 0xe7fc6dbfdfbfff3f3bf3efdffe27f0492f1e3dbc3c32828f1b604925fc0fffc03fd543fd7ffc0fffffb6defdfb7ffffffffdf6dfffff924ab5683ffffffff5600f036f1c701fc1ea803ea8001c70ff9ca69ef9bb733bab33acd6da000f145001c042800c28000410
  | 2, 7 => 0xfc90e20fe028157fc157ffe00f41246c0fdf803f1503f16fdc0ee7fc6dbfdfbfff3f3bf3efdffee38c249cd9b373332b332cd6da924afff54a97febebc000f9ff027f0492f1e3dbc3c33c3cf1b6cfc90e20fe028157fc157ffe00fefbd249efdfb62222aaa8896d0
  | 2, 8 => 0xb7faffff5ebffebebfc3cf9ffcfc9ae3dfe03e557fcd57ffe39ffffffffffffffebebfebcf9ffcffffffffffffffffffffffffff27f5492f1f7dbc3c33ebcf1b6cfbefb6defdf37fffffff7df6df924afff54a97fffffc000ffff000006db54a97c00000000a9ff0
  | 2, 9 => 0xdb6fb6defdd37ffffffd7df6df00000000000000000000000000fdb5fe0fffe83fffc3fffffc0ffffffedffffb7ffffffffffedfffffb6defdfb7ffffffffdf6dfffffb6defdfb7ffffffffdf6df27f0492f1e3dbc3c33c3cf1b6c00004921020484444044532925
  | 2, 10 => 0xfc90c20fa028157fc157ff600fe38c249cd9b377776b332df6da4925fd2fffd5bfd543fd7fff6f6ff5fd2ffffdbffd73ffffff6fe7fc6dbfdfbfff3f3aa28fdff0fc90820aa028157fc157f5600fe3ad249cddf373332bbb2cd6dae38c249cd9b377372b736dd6de
  | 2, 11 => 0xeffdb49efdfb7fff7bfffdf6df924afff54a97fffffd557fffffb6da4bf1023fc02abc02820bf000000000000001414014306003fdb5fe0fffe83fffc3fffffc0f26d0492f0a3dbc3c3143cf1b6c024a00700001c0003c00000070fc90ebafea3f957fc157fffbef
  | 2, 12 => 0xfc90e38fe03e157fc157ffe38fe3ef34dcddf37bb33fbb2cd6dab7fadb6f1e3daaaabe828a1b6026d00120003d80283002800360ffff924ab5683ffffffff5600f924afff54a97fffffd414ffffcffffdb6fbf7daaaabeaa8a1b606db5900ab5683fd543fff5600f
  | 2, 13 => 0x27f0492f1e3da82832828a1b604800800aa0001555415575600ffb8fb6dcf9f373f3ef3f3cf6dbffffd34fb57c3fffffffff630f27f0492f1e3dbc3c33c3cf1b6ce7dc25bcd9bff33b3b33acd7fafc90e79fe0be557fc157ffe79f24900000002800000002800000
  | 2, 14 => 0xe79c249cd9bb73332b33acd6dafffff3cff57e3fffffffffe38f036f1c701fc1ea803ea8001c70180392402040008084080000006db5000ab568000003fff0000fe38c249cd9b373332b777cd6dfe38c6dbddbb7f3332b332edffa00000000000000000000000000
  | 2, 15 => 0x900a26d0408240028c0000849048052490e1c24000003c308493ffbdb69efdfb7fffebfffdf6df1803db61224480c0c40c122921d80fb6d0e1c243c3cc2800e490fc90820aa028157fc157f5600ffc90efbfeabfd57fc157ffffff012500001540000002a8000000
  | 3, 0 => 0xb6da0360003d802abc02800360000000000000155540000560004925fd8fffd63fd543fd7fff8ffffffffffffffffffffffffffffc90e38fe03e157fc157ffe38fffffb6defdfb7ffffffffdf6dfd80fb6d0e1c243c3cc3c30e493fc90e3bfe03fd57fc157ffe3ff
  | 3, 1 => 0x924afff54a97fffffc000ffff0924afff54a97fffffc000ffff0fc90e38fe03e157fc157ffe38f036f18601f41aa803ea8001860ffffdb6fbf7dbfffffffff7b6f00006db54a97c00000000a9ff0924afff54a97eaaabc000a9ff04925fd2fffc4bfd543fd7ffd2f
  | 3, 2 => 0x924afff54a97fffffc143ffff3fc90e28fe03a157fc157ffe28f036f1c401fc02a803ea8001c00e7fc6dbfdfbfff3f3bf3efdffe27f0492f1e3dbc3c33c3cf1b6cfc90efbfeabfd57fc157ffffff4b6ffc7fffc1ea803ea80a9c70ffffffffffffffffffffffffff
  | 3, 3 => 0x900082000000157fc0000560006ff0e92ffe3dbd7d73d7fffb6f036f1c701fc1ea803ea8001c70fc90e38fe03e157fc157ffe38fffffb6defdfb7fbfbffbedd6de924afff54a97fffffc000ffff00000000000001555415575600f00000c300a81c0000000001c70
  | 3, 4 => 0x900a02d0000240028c0000009003651c201fc1aa8032a8001c6000006db54a97c00000000a9ff0fffcefbfffbfff7ffbf7ffffffe490618fc03e153f0153efc38e4925fdbfffd7ffd543fd7fffff036f1c701fc1ea803ea8001c70efbd249efdfb73332bbbacd6da
  | 3, 5 => 0x6ff5fc0fffe83ffd73fffffc0fef9c249ef9bb73332b77fcd6dfffffffffffffeaaabeaa8a9ff0fffca69efdbb7f7ffbf7fdf6dfffff924ab5683ffffffff5600fe3ec2cbcdfb3fb333bb32cdefab6da03c0003e002abc0280038000006db54a97c00000000a9ff0
  | 3, 6 => 0xfedab6dee8bb7ffffd57fdf6dfb7fadb6f1e3dbffffe828f7b60f7feb6deddbb7ffffff3edf6defffffffffffffffffeaa8ffff0fc90ef8feabe157fc157ffff8f00004921020480000000020920936ffff55fd7fffffea80ffff0024a1c700a81ea803c00001c70
  | 3, 7 => 0x27f0492f1e3dbd7d73d7ff7b6f24900000002800000002800000ffffffffffffffffffffffffff6db5000ab568000003fff0000fb490e38f403e157fc143cfe38cefbd249efdfb73332bfffcd6dfffffffffffffffffffffffffffd80f9240a14003c3cc3c306003
  | 3, 8 => 0xffffffffffffffbfbffbefdffeffff924ab5683ffffffff5600f27f0492f1e3dbc3c33c3cf1b6c27f0fd2f5ebdbffd73c3cfff6ce38c249cd9b377776b777df6dfe7bc249eddbb73332bf3ecd6deb6da02d0003b402abc028002d027f0492f1e3dbc3c33c3cf1b6c
  | 3, 9 => 0xfffff7dffdff7ffffffffff7df6ff0c92fbe3dbd7d73d7ff7b6ffffff7dffdff7ffffffffff7df18039240204015d5c55d75600ffc90820aa028002a8002800000e79c659fd9bf622a2a228a97d04925fc0fffc03fd543fd7ffc0f0000000000001555415575600f
  | 3, 10 => 0xe38c249cd9b373332b332cd6daffff924ab5683ffffffff5600f4925900ab5403fd543fd75600fe38c249cd9b373736b373cf6dbfc90e20fe028157fc157ffe00f024a00700001c0003c00000070fffff3cff57e3fffffffffe38f4925fc0fffc03fd543fd7ffc0f
  | 3, 11 => 0x18639a60264088c0d48c1028214925fc0fffc03fd543fd7ffc0fb7f0cb2f1e3dbd7ff3c3cf7b6c2490492f0a3d943c0143cf1b6cffff9e7abfe9fffffffff57c7f036f14501dc16a803ea8001450000049250a15800000000a1b60ffff924ab5683ffffffff5600f
  | 3, 12 => 0x27f0492f1e3dbc3c33c3cf1b6cd92fb6daf5c27fd7cffd75e49ffc90c30fa03c157fc157ff630fffff924ab5683ffffffff5600f4b6ffc7fffc1ffd57ffd7ffc7f01251c001fc02a8002a8001c00fc90e38fe03e157fc157ffe38fffff924ab5683ebebfebc5000c
  | 3, 13 => 0xd80fb6d0e1c243c3cc3c30e493fffffe4fffe83ffffffffffc0fb6da03f0003fc02abc028003f0000000000000000000000000004925900ab5403fd543fd75600ffedae3ffe03fd57ffd57ffe3ffffffffffffffeaaabeaa8a9ff0ffffb6defdfb7fffffbbadf6da
  | 3, 14 => 0xfc90e30fe03c157fc157ffe30fda4affffea97fffffd557ffffffeda924aa0283ffffd57f5600f000024904082400000000084900000000000001414014145000c000061854016000000000a8380e38c249cd9b373332b332cd6dae79c249ed9bb773f2b73edd6de
  | 3, 15 => 0x4b6ffc7fffc1ffd57ffd7ffc7fe6d86dbfcabfff3f3953efdffe924afff54a97eaaabc000a9ff00000000000000000015570000fe38c249cd9b373332b332cd6da000001b00017c00000000003f0fdb5ff8ffffe3fffc3ffffff8f036f1df01fd7ea803ea8001ff0
  | 4, 0 => 0xfc90e38fe03e157fc157ffe38f6db5000ab568000003ebc0000cffffffffffffeaaabeaa8a9ff0ffffffffffffffffffffffffff27f0492f1e3da82832828a1b606db5000ab568000003fff0000f4925fdbfffd7ffd543fd7fffffb6da03f0003fc02abc028003f0
  | 4, 1 => 0xb7f0ebaf5e3fbd7ff3c3cffbec4925fc3fffc1ffd543fd7ffc7f00006db54a97c00000000a9ff027f0492f1e3da82832828a1b600000000000001555415575600f4925fc9fffc27fd543fd7ffc9f4925fc0fffc03fd543fd7ffc0f49259c0abfc03fd543fd757c0f
  | 4, 2 => 0x4925fc0fffc03fd543fd7ffc0feffdfdbfffffffff7bffffffff26d0492f0a3dbc3c3143cf1b6cffffffffffffeaaabeaa8a9ff0036f1c701fc1ea803ea8001c7000006c054a80000000000a9c00fc90e38fe03e157fc157ffe38f
  | 4, 3 => 0xfff0ebaffe3fbd7ff3d7fffbeffffffffffffffebebfebcf9ffcfff5ffafffffbffff3ffffffef6db5000ab568000003fff0000ffc90e38fe03e157fc0028fe380b6da03f0003fc02abc028003f0b6dafff54abfeaaabc028a9ff0eb8d249cf9f373332b3f3cd6db
  | 4, 4 => 0xb6da03f0003fc02abc028003f0fc90e38fe03e143e8143cf838cfdb5f38ff57e3fffc3ffffe38ffed0ebafea3fbd7ff157fffbefda4affffea97fffffd557ffffffffffffffffffebebfebcf9ffcfffffe4fffe83ffffffffffc0fffffdb6fbf7dbebebfebcf1b6c
  | 4, 5 => 0xffffffffffffffffffffffffff6c90000aa02800000157f0000ffc90ff8feabe3fffc157ffff8fd800e38fe016157fc1557fe38ffffffffffffffffffeaa8ffff0ffffff6ffffdbfffffffffff6fffffffcffffe3fffffffffff8f900ab6d0408243c3cc0000e490
  | 4, 6 => 0xfdb0eb8ffe3e3d7fc3d7fffb8ffffffffffffffebebeaa8f9ff0fffffe4fffe83ffffffffffc0ffffafffffebfffffffd7ffffff4925000ab540000003fd70000ffffffffffffffffffffffffffffffffffffffffffffeaa8ffff0ffffffffffffffffffffffffff
  | 4, 7 => 0xffffffffffffffffffffffffffdb6fffffffd7fffffea80ffff0fff0820ab4283d7ff3d7f5600fffffda4fbf683fffffffff780fffffffffffffffffffebcffffcb4900380003e002a8002800380fffffffffffffffffffffffffffffffffffffffffffeaa8ffff0
  | 4, 8 => 0x936affff5e97ffffffc14ffffc924a03f00017c02abc000003f0ffffffffffffffffffffffffffdb6ffe4fffc03ffffffd7ffc0ffffffffffffffebebfebcf9ffc4b65fd2fffd5bffd73fd7fff6ffff0ebaffe3fbc3eb3c3cf9becffffffffffffffffffffffffff
  | 4, 9 => 0xffffffffffffffffffffffffffd925ff8fffd63fffc3fd7fff8ffedaf3cfe03e3ffffd57ffe38ffffffbefff7fbffffffffffbeffff0ebaffe3fa82ab2828a9be0fff0e38ff43e3d7ff3d7ffe38fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 10 => 0xfffffffffffffffffffffffffffedaffffeabffffffc028ffff0ffffffffffffffffffffffffff4805b400e1c003c1403c30e403
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 596 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 596 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 596 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 596 then wireAt i else 0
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
  | 5 => 5
  | 6 => 66
  | 7 => 992
  | 8 => 584
  | 9 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xefaf7cc9b8fc1cfd6e4e3f1a2956a08a20d53dee
  | 6, 0 => 0xf50c979ff3f85725f2d22b29f0e03319ea936afbe4d84ca6d566a50dd4c587a0d472d36ad341c664cd708399cb2b6903c64fe5fbc3e6d67ac1502b43c0b679c8b0b4eef6a8244d46a5c3bba6a2248bc099a9691d8ffe208c8d3376ae8cf0d11d8c03f42f8a09173489df2ef4807d8b207fa5ae5978e77e5a6c6130bb654a0ef7632caeb65d33c2c15b1297ca57feec335751e4f256e69fc654b33c9b53b6e32a505967344aa3355146922474428598cb3b85ec90345ff819343d886f2f8689882e4448f12b756ebe2a7b249b29858af52552f32420df12ea1e2820651d61491915d683c114ba7d4612d35ce91131a3fa10f31b640bbc3f1e0944bef201dec8cf
  | 6, 1 => 0xfd8dfa3bf827b5e1
  | 7, 0 => 0x1145afce110d860010f36abf10daede3106e8c78105fae6e105286ac103489f20fbd46410facef040f944e600e1556d90dac57240d63f2d70ce706bd0cde70a10cd582ae0c7697f70c6102920c51f0e90c33e2950b5267ab0b4a6ae40b4507a70b3b99760b20eeb60b20270b0ac65b250a9c659f0a91bd830a5779500a3ba75e0a3627780a33c40309f9386e08ff05a508b4f0a30898c72f085d631f0854b334076ca8b5074bbdc20706b2c406e2624606be0edb06b831c805fab79005e56fe505ad6d910508f76c04bc783904311bd204149159039fdf87039d8bc8034829b802f1115b02c3ed500285c8da025be68501c0a2e70126197400fe0bba00ddacaa
  | 7, 1 => 0x221f48e121f97daf21b68f2821811b9d21418647208cfc25202c095d2022bf7d1ff036351fd811c61f0d534a1e9c7e4d1e88c72e1e4bb9171e01f7391df2033f1dd37b561dcdaff31d54a8761caf01861cadccc41ca124e21ca0296d1c9b82401c58d3871c1b4f211c159b971c0f84c21b8667f21af33dff1abab8251a156fdb19f69888195cd326195744361919e216190d62d6183977af1815c0da180d010817bf34b4175808f0172286eb16ebb48e166030cc165ad6cc163e723d1625dedb152e337514a7a45914a557e014a27132146ac20b13f7d325137d159a13525e14130fd46b12f79db512595b2412344f22120d0f3e11ed677b119b4df5115dfbf9
  | 7, 2 => 0x321c086430cc821c30be63353043c96530166e862fbed9f72fab4cf62f3b37e52f30353c2e30869a2e2d98992e17c79a2dc2b55f2d3c4e342d3b36c72d36a8552cf997152cd3970b2c76e7bc2c46766c2c3c23272c0e6a0c2ba14e5f2ae907422ad287a52a5c92ff29d8b8d129440cf72931c0292899f5ac2891e9e2287f38ec2879f2b528727a44283e1289279ef9052780561127480c6d26eb0ba526cf67d3268b581726668a43263606932605cd0d25fbf88525ddddd225b8ea7e25b09a1425952790256d331d24fb646024e08d7224dfa62b24b2ba8123daf1f323d66c0123bd7fd623a126b0231f235d231d34e3231151c222e7075722cbbd57225358f3
  | 7, 3 => 0x44376a1543dd4b3943c3903843c02be14316f3cd42d1484942bf322f42671da64264aa9e425cbab842281bed41e3a4fe41d1236f411cef8640f764a340bdba3d40b38b23407c8821402224163fea01423fbe81843f9cedd33f61959f3e9706b43e87621b3e5784fc3e4366243e2400eb3e0a85763d644c093d49fa513c6736603c58ab683c1d7d8b3bdb04733b8dcaae3a15bdcf398168a8393dcc74390a1faa3804dfb937fc627937ed4d1737e6f41937d726b93764086736e9b4de36b4cd4d36b1bf2b3652973f362166ce35d2ac593582d56734fd8f9434f5a8ff34e5111d345fed0e3431acea341521d83407c4b8336bcf10326242f332607e9c323dae2d
  | 7, 4 => 0x54101a5e53f4d42853e2c529536a91e2532dee8452b0354c529eb812529265b7527949cb51d60f31511a28bf50ffbcde50d3f88950bff38b50a89573508fbf73508cb8124fdc9dd44fd0fd9e4f7b1cf74f3155844f29e0d14ea8df604e04f6154deb8f024dd2f6ac4dcababa4dac8f334d9eef3e4d9065bf4d849ff84d5727714d4045134cdeec904cd089404bf172314bf005174bda97b44bd606374af7ca634add0e754a959da34a8dc97d4a80849f49dd75b74969bd20495da13b48be4be248977e174884a17c487a7262480d3d3747f4ffc147bc7a9a4763d512472878c54669239345d8022045cebaee459acc52453a4809449cab7f448f31c9446036eb
  | 7, 5 => 0x61282ace612176f4610e0eaf6107235260ec5020608f099e6026668c5fd6473d5ef28c9d5ee1b02f5e7af0d55e7a70745e2af37d5e0501665dfd2e695ddd122b5da550395d8b50955d8215b45d81b6995d2738d75ce7a7d85c8581a55c5f2fc45c4423e25c33a1f05c19f3645be9bf4c5bbb63e35ae63bb05aa9b1995a9e3d925a6a83db5a3f1ea55a25d20559fde2ca5973576b595a8fb55911a69158e63e395886daca587c40115821f3d657836091571ac8f0570ee07557070c4f56b5173b56b3893556887ab05600458e55d71e3d55cf124055c1e82855a2406955662b0854f92f2554b4e4d154ab2a7e549c52655476faa35463fdb55442c4755422d80d
  | 7, 6 => 0x7347d38f731e70dd731551ac72f8ebd372bce2ca72b66a12728c1df772562a0c722e46e5722a8a6e71d703ac71b9222871809d01716e49f3711957f670b3aaf070abd6ca6efd7be16e9a90b96e295eb96de78ef06da1d0876d069cc06cd6c8606cae71b66c8448876c57a95e6c35f3ef6b7f01cc6af397156ad57c626a7398016a5d6d8d69d744bb6974e56669745b96695270b76936a51168f996fa68c920746889e0736807888b6770f1946706b16a66c92d0466b5d1216681715a665459e06602c52a65b1479c65375fbf651a5e0d6501af0364e7d4c564cfb05663e67dd563e0daa362ef82f362e9a1cf62d1bbfe62ccf2c4629bae8561c630e361434150
  | 7, 7 => 0x82ef922682cf094782bdd06b8294d1fc81d3c32f81a119188162ab30816145a28141899c81123de18110468180e6c36080b868b77fd73f5e7fa386e27f7890767f34ac6f7f16c98d7f0d5c5f7eb5a29b7e7907387dcac1e47dab24af7d6c15fc7d3698b97cee6e4c7caee35a7c8e66227c8018a97c5ba6f77c4e2c1e7c35fc257ba4ee717b3c6fc47b2246947af6e92c7a9af9cf7a6cb7da7a36134c7a33cbf279f6d08479a807f878af36c17897571878273e627825b27277d7ebe67791050e7759e1837718926876bc47ef768628ac7684d7477609b9cf758df98c756ed0747567283f746f70fc746f14e6741e909d740f871773a2ad45739dd0d773904949
  | 7, 8 => 0x95b92b5695b7921b958aec589574a0109555e7ed93921dff937bc7e493455bfa92f82e8e92addc80927c3e889254013c923e8a8f91c827d0919a97cf911ba78c9110daea90f3924a9066cae3901edd428f0e14ce8eec82708ee547f88ed7b53c8ec5d16a8ead077f8e51afca8e4095808e2833808d31ab898d158aa78d0fc2b58cb4192a8c5bedf68bcf54e98b4205528b1197d98ac96ee18a6c67b389a815928986d05988d4e9c9882df267878ee184875bf53f8746381b8739ef878706894b8698f625868ac88b867a875885ef033385b558cd85ab29b38517eb8784e0a4b384948c638422344c841b1ca483f258eb83bdb7d783b3d109836a57f883273451
  | 7, 9 => 0xa6d67604a67bea5ba640357ba637c91aa61fc95ea616e4bfa542a7f1a4d55030a4d3afe8a4cde5cda46037bda3c6529da2d4b0bba28f9fb3a279b444a2123d2ba20951b7a1d88848a17cfcbda17419bfa13bc272a0fd57dfa01408eba00a0aa49fd19a899f62c2b49f6208409f5aee8e9ef5815a9e522e459e103f359e01671c9dbfc3e49d94ea5e9d8ab8f29d693aad9d66ebda9d1992669c96a6b49c83ed149c5450049c1267809bd8e9f99bab27c59b9919d19a8f705399d39a8b99c1946699b1f7a499a3ea32993a630599341ec8991a769d9907b8ee98d14287985a6d16983e43a297acbdb1979656a296d95f6596cabf279699d7ee96908a2095cb81c5
  | 7, 10 => 0xb908a40ab9042b79b89a4bd5b88be143b8160f6db7ae08a2b7abe818b78e6097b777c4cfb76678ceb7599c14b739b4d9b6783b91b655f301b653d341b653c9a5b6223002b5f54fdfb5cf44b6b5c9bb84b5c72fceb5a4d64fb5a40fa5b5a174f8b5835a45b57b861fb485229eb398956eb2df2d80b2b73e45b17be717b14f47eeb12d927fafc83bf0afc067caaf12edf9aef18a41aed2362eaecd5a69ae4a0f47ae42d19aadc0bf04ad977fb2ad6fa7bbac93430fac3a708aac1dc4f6ac124d99abb50135ab8d39dcab790feaaafffa6caafa63baaa9dcb49a964a337a9514cd8a9430d46a93de178a8f94be6a8b2df49a86b4b78a84df81ca7d3d57ba7466edc
  | 7, 11 => 0xcb82671bcb6c6a60cae3e5e9ca8e7499ca6dabcfca0578e5c9c41893c9bb3a42c9b8ff51c926e51bc91f10f5c887f139c861f688c7ffeebcc7f433a2c7dde41ec7a849aac76e04fac7696402c70984dac6db6c58c6ccbd27c6adc326c6ac3bd8c65ac91bc654369ac639282cc5ce5269c5c05a0ac57678aac5042eedc49e94e4c47e3942c3487105c33fdbf7c30144a4c2cd0c77c24e5a2fc219a844c207bf66c1cf7eedc18604b2c1816788c158b9cac11c134cc1031900c0ad224fc09c8d01c066b090c03691f8bfee87bcbfb78c9abe8be309bdf972cbbdbe8c31bdb64b1ebda6d551bd67066dbcdc24c8bc9c0c5fbc40f28bbc1030f8baf02130b966b376
  | 7, 12 => 0xdb2290d7db126aabdaca731eda7d8061da4d867dd991289ed962ace9d9541a87d90dbaecd7eff94dd7b762f6d7a88addd7a57b10d786c149d761f70dd76134f7d74b9fccd723b091d71e4fb4d6cee20ad6162280d5fe1004d5858dc8d5836aced53a5323d4f9c91cd4a2d4acd4a059ddd46a395dd434ae3cd42cda16d3a750bdd39c51fed3984e2ad38d79e5d382c7acd31fd210d3014440d2f411f7d2ba8ec5d1b12bfdd168923cd146d3add10a9143d0a00e0cd09ce116d09a36e9d06336b0d05e2ec6d0590796cfb91ec9cf426a46cebd5b67ce860bb7ce85770acdf784aecdd1fc9ccd3d5fe9cce96a17cc76e58bcc3dd6abcc15e770cbc5e90bcbc0b069
  | 7, 13 => 0xe88dc7cce8439837e804970ae7c77049e776c717e75d9edee758663ce716cb7ce6e9c486e6d02b6de668c321e619fd63e5fdd998e5eb0704e5e8cc9de59e1bbbe58bbf71e52a800ee453c108e4428f14e3e840e8e3c85480e3b596d1e3a2571ce38693b2e30f56ece2a5312be2443485e18e4544e1580fdde11b01c6e10e2e7de0f8803fe0c3e70de0656ffee05786c3e0277a65dfcc4edcdf6f721cdf5e8ecfdf358e02df1f8867df005d97dec90c15debbf3e3ddf1c139dddf88ddddac1979dd777b33dd41dc4add2a1c6bdd1950dedca5f28adc7605b3dc71d6f2dc48edbadc185a64dc16dd87dbfe6663db89aee9db8828b0db640746db57c61adb5565ae
  | 7, 14 => 0xf7c4f1aef7aedcd5f766e720f7610cd8f72cb833f6be1b59f6851e78f64e45d9f6371d7cf626edcdf5ef83e5f5aa601df5a8419df59009adf53ae9b1f4fa62bcf3e928d1f3cf99bdf3077764f2ef5589f1bd2ebdf1864521f1710cb0f0cda741f092b589f00a7f76effe0a6fefc8a02fef8121b8ef7bc3b0ef78e883ef505835ef393e75ef102628ef01d871ee9f484bee5ea42fee5c41c7ee587d50ed828e9eed489653ed279227ed10be9eed0991efed04cc2fec007132ebe9a055ebbf6fd7eba62559eb8e4cddeb7388ebeb693e5beb5b6847eb51c987eac73b67eab87239ea993233ea123833e9a35f3de9764113e95de944e9000c28e8f1bc24e8bdf12d
  | 7, 15 => 0xffe7bfc0ffdf9f6affa51c9eff71ab92ff68985bff49b02fff3fcb85fe1ca0f2fde618fefdbce4a6fd9c6aa0fd8d0b63fd3b8b21fcef2995fcd3c5d1fc6ebbb2fc29c4fafc09642efbfd25d1fbec77adfbdb7062fba17b77fb48ea22faecee6ff9fde3c6f9ceb346f98415fcf8b10098f8ad77d9f84907b6f7efff24f7db01da
  | 8, 0 => 0x165c071915d1728713d5d67113a0aeff1398ef5013172ba7127e08431212504611f56dd811aa665d1133706110fb98ac0fd78a7a0fccaf800f3fa5900f3ad1d20f0eb80d0f011b9a0ebc67fb0dd52f760dcb36fc0dc84fe20d82bce40c773f860c0d30c80abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a332f510a318f150a2c1565089092cb0833f081082f42f2075725aa074f616d074f518406f85203069910f8068a0226053879fc04d9263804c06354048b09aa0455b23903c5ab72030b9f2e02b2e7c002b1b26b02aad2c5029f3d0302364b0c01dbcf080151f42a012c952500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x31f62cad31cd2cc231a90883316d48f4315793512f0cf3a02efde7d02efb36e42ee480802e1d54c32d5db3a82ccb26342c76797b2c75d4d22b7606152b6edaf12adb030f2a709c152a4383fa2a2e847a2a03bd0c29c1469029bd37e2299e18fb298a64c9292cd5a028f77bf628c93b4a287751382770017727335ae826e82b01264ef7d72629e4ba254a64ef24ebbc022406283b23c8f7f123ba19b02337f35b22cbe4a52272cfa3224ab5591f6c42e51f598dcd1f233dd11e9031351e1f0c7f1de9b2d51cb620801c4f9d401bfa5e071b7a5e6c1afe2ed51aea0a4d1ab270b81a3c9bce19cec221194af0fa191da05118f6971718d249fc182316f11795e897
  | 8, 2 => 0x4ad6c4c94a46c8134982a83a493fdda948729a8747aa86504732c7a1465f8381460f732745c4a49d4518904744cc331244bce07c446b0d1e43007ac4429afbc44273a13c4223348341bedf3841579f7d4127055141063c87404f1c0b3ff68f7c3f96d4a93f565a033f3c68383ef803273d79f0be3d64d1663d4653de3d421e443cecc7523c82caf53c7335f03c1a0eb13bef7fd43b7a38d33b772aa23b6203c23b26574a3ac240543a93fdb63a4adc8f3a3de66b391d2efe38e13390378e462f37839df3375cae6737599ab236b8da2f3681c02036749073357b370535758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f32624d2e321af598
  | 8, 3 => 0x668492776673a3f3661c891c65ac0cb865a9e554658d4dec657e3cb164fe0ced64ea79b163e0daa363ce40ab632cf89862e1516561ea5a3f61cbcfb8611f4c9560e283725faa0f485f0070025ec4e5225dfdfb1f5d9313835d2be6265c99a7b05b8e454f5b642e405b03cc9f5ab1743c596d879459140b1a58d9d4175843cc145709eed657071c3856cab36256b3b5c65628883b561f193b55802c59551bf51d54e7127f547a381d53f686ff53f2a6e153af9a6d536d36bc52d9dbb351e8ca485146eedb4fd5168d4fb656414f3dc68f4f23b3f54ee79c974ddd2f934d654bd94d625a1e4d4d1ae64ceeee9e4c197ce34beff0934b8bd0864b68370a4afeb504
  | 8, 4 => 0x800163fe7fe33ba27fd0a08c7fc58d287f3218677e22d36f7e1a41d17d7af2fe7cd1c3137cc8d37b7c5139427b71e4607b0410d47a73dcc57a72d59579eed83c79eac4a479925e6378684b4e77e702e177b1a937775fe21d7703944876ce8273769239d875a338447583527674c2d76b74b531aa7433b9e774202eff7404923073f2d574731551ac71d9b716716e180b712eded3712464306ff842d26fdfd4706fdeeb236f7703606efb5b9c6def1a866ce1db266c7230226c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916ba28d866af34b896a9e97986a43e066696c7d4d68fd01ac68cac957687be4eb67c3833567226952670c27f966a83bea
  | 8, 5 => 0x9ea809f79e87d3649d88b8ae9d5b9bb69c5f7a039c2db8489bab54569a6fb1559a6434249a2e810c99eba47299d191d898a02c33975a855b972cc7c8969dce76960e6f8095f6170295cf9faa95a5e4029575775e9462b9ff9430861d93ed392e92e93b1e92586433916cbbed90bdf752904481bd8ed83cbc8dbb17a38d9263128d8d8c8c8d6196138d217f1f8cf5db518c564a1f8b44b64e8af104c38abc432d8a80765f89aaf21e891d8b7388d6de54887d9a7e87d44ae687b9792f878f7c00878bfb77863dcb3485618e77848e7339847d64f584515c6283f51b8583eba4b283cb0ce1838f11738245fc6c8166b8128162dfe3811449ba80bf2f298059a252
  | 8, 6 => 0xbea0b357be46a967be3cff8dbda79e73bd803bb0bca947c7bc1bf5eebbec2fc5bbe65413bb73ec4ebb57e24fbb314856bac7e909ba84f501ba7e6cadba5dd02cba193071b9a9397fb917cd8fb91526ddb8d96746b89cf869b87c35b6b6d8d75bb68da774b5f3d32ab359fd8cb31d631cb2716118afe6373aafb0dd90aec60e88ade48d5aade1302badba9d43ad8f2f48ac905a35ac0707d9ac03c689abd1ae2fab8343f3ab80dad7aa913bfaaa8f5ebaaa57ed2ba9167427a854886da8249728a7325707a6c36e48a641cd3da637c91aa54897d8a4c972f6a445f1fca3bc95ada390573ea2bcd0bba250b03aa1b7ccb99f8dc5079f7083209f586b5d9f1e214a
  | 8, 7 => 0xd9ce1a0cd9ab3204d962ace9d8a178c2d85ec19bd7a55292d714b7dfd702bf77d6069045d5e16ecbd5785759d56a2110d5615f69d544fd3ed4faffb6d4029aa7d3803890d3261dd9d2e7ae7fd2cc32a8d170931fd12c9509d0a58c92cfa4eee7cf3c511ccf2bfc21ce8acdcdce88a557cd8669b3cd75390ecd087d4bccf611f9cb56f0a8cb4cccc0cb0bf4d2cb078035cad798a1caada87dca247a61c7b2b977c749d4ecc6ff1725c6961c3bc5abd254c57678aac541960cc520b378c401c7bcc37a77fbc35c2706c31a71ffc28895cfc25b793ec24ca125c23db30dc1c961a3c1a17268c11ea7c2c0b1d38bc0847af0bf932072bed389eebeb27013beaa9bed
  | 8, 8 => 0xfa8ae9a3fa15893bf9e8ea12f9cf5244f9305a69f7e6f7f4f6ba45b7f6b1a46cf65a6128f6318ff3f60d202bf4ea3e47f4d53b27f4a87c20f45aea18f425906ef3e99500f3481209f2d294c6f2d2750bf1c13b9ff1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0c94cbff09436cef0787967f02010b5ee2ab061ed407379ed235708ec49cb77ec02065ceb937f53ea205b2ae9ece1f0e9c11186e9b0e5b2e98d012ee955a311e90c618ae87f2d23e7b46f4be75a5974e7484ecae6593239e646e807e5b9d19ce4f1973be45009ede39c45fae2b31bb3e1f7d916e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4dd4e61d9db9620ccda3e4308
  | 8, 9 => 0xffa59132ff4ee851ff42f187fe02d276fd7c02acfb7f6cb6fb741cc7faea3f8c
  | 9, 0 => 0xebbf6fd7d292fa8ecbc2a3a1be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x451d9420d4400eca28841a8801e13510845100228eca106a200784d442114400
  | 6, 0 => 0x2088a1a86000000000000004000000000000800003050820000000000000020000018048800000000000000800000000000100000000000020000014450800000000000000801d9420d4300002108a1a860000000d80508000000000000010000000000001000000000000000000c105080000000286090000114410d4300000000000000200001143508000000208841000000000000001000000000000200000000000000000000000008000000000001000008c9a84000000000000004000002460100000d442114300
  | 6, 1 => 0x3b2841a8600000000000000400822286a1800000000000001000006081c40000000c0018800000000000000800000000000100000609a8400000000000000400000000000080114420d4300000000c9a84000076508350c0000001b082100000000000000100000000000020045104350c00000002c609000000000000001000008421a400000000a30480000eca106a180001144101430000000000000020000000000000000000000000800d442114300000008218240000000000000000000000000008001442114300
  | 6, 2 => 0xeca106a1800000000000001
  | 7, 0 => 0x6a004400000018d05880000001b00110000000354d4200000008202c4000000181430800000000000001800000480220000000c222a400000000000000400000b2091000000000000004000008c00c400000000000000000000246a100000001649420000000000000020000000000010000000000000000000000000300000c021a4000000194038800000000000002000000580e20000000c0a10400000018440480000000000000200000401012000000000000006000000a0508000000000000000000000000000
  | 7, 1 => 0x2c9a840000000140388000000000000020000045014200000000d2084000000000000004000000000001800004111520000000841a8400000001505080000000240b100000003500a20000000000000060000000000010000000000000800006210120000000c221a4000000000000010000021001100000000181220000000090144000000006050800000023005100000000000000100000000000080000012350800000000000000000000000000400000c00aa400000010c434800000021a091000000036055200
  | 7, 2 => 0x600000000000040000000000018000065101200000000b014400000010430480000000000000080000254d4200000000a828400000018045480000000000000200000058142000000003024400000000000000400001326a10000000324d4200000000b004400000000000001000000000000180000621152000000000000006000000000001000002288a90000000000161000000084a1040000000000000000000000000008000000000000000000901c400000000000001000001b00a9000000000000002
  | 7, 3 => 0x1604880000000046a1000000000000000000000901c40000001150288000000000000000000001908200000006098040000000d8054800000000000002000000000000000000c0a10400000018025480000000000000080000621052000000000000000000010445080000000000000200000354d4200000008a804400000010400880000000b26a100000000000000400000c682c400000001203880000000000000080000600d520000000030244000000000300400000002a091000000065002200
  | 7, 4 => 0x2000000625480000000000000000000000000010000000000006000005904880000000000000180000000000000000003192400000000000000400003088a9000000042016200000000a82840000001080388000000000000018000000000004000000000000800000d53508000000308409000000000000004000004c8244000000002304800000002c6a1000000000000004000000000000000000000000100000000000008000000000001000000000000200001083148000000000000008000046055200
  | 7, 5 => 0x30044000000000000010000000c0910000000360152000000000000008000001205080000001326a100000000000000400000000242000000194434800000012a0710000000600552000000000000000000000000001000000346a10000000260552000000005004400000000000000c000018862900000003240e20000000031a84000000114350800000000000002000000000000100000840aa40000000000000040000000000020000000000003000008621a40000001803148000000182051000000000000004
  | 7, 6 => 0xc22124000000000000010000013209100000003540e200000008c12a400000010805080000000000000080000154542000000000000000000000000000400001b04a900000004100a200000000101c400000010435080000000000000000000264122000000000000004000001645480000003008a90000000018d520000000c421a400000000000000c00003020b100000000481420000000000000020000000000010000000000002000004100220000000c422a40000000590488000000000000020000000000003
  | 7, 7 => 0x2c82440000000d400880000000000000180000000000040000000000002000000000000c000002c011000000065508200000000000000200000060388000000000000000000000000004000004a82840000000000000100000034841000000063416200000000d028400000000000000c00000008408000000324142000000000000006000005935080000002288a900000002108520000000caa0840000000c105880000000246a100000000000000400000841a8400000000000000c0000000000008000000000000
  | 7, 8 => 0x200000122548000000328869000000000000004000000000000800000004504000000000000008000032412200000002c9284000000108410800000020862900000000000e1000000000000002000000041040000000b209100000000000000300000ca01c400000018d0588000000000000020000000002100000000000000200000d40288000000000000008000000000003000000000000200000d901880000002302a9000000035014200000000000000000000000000000000210091000000002802200
  | 7, 9 => 0xca004400000000000000000000000000180000000000010000000000002000000000000c000012a4a100000000000000100000820aa40000001884048000000000000020000016412200000000002820000000d942080000001a80910000000000000030000000000008000000000000c0000000000008000006908200000006a8284000000000000010000000c0910000000000000010000000000006000018c454800000000000000000004101620000000c0a10400000018143080000002080710000000600d5200
  | 7, 10 => 0x2c82440000000d5048800000002c01100000000080e20000000000000020000181058800000021086900000000000000400000000000060000000404400000000c05100000006110d200000006c0aa4000000108008800000018a011000000000000001000006c12a4000000002048800000000c0a100000000000000000000c021a40000000193508000000000000008000006904200000004c9a84000000108350800000000000000800000000000100000000000060000012038800000000c01100000006210d200
  | 7, 11 => 0x820284000000181058800000000c0910000000600d5200000004c9a8400000001a4108000000000000010000061095200000002a80440000000000000040000000000008000000000001000008a22a400000001602880000002304a900000000280e20000000000000060000000000010000002c6a10000000000000030000000000000000000000001000000aa2a1000000036414200000002088040000000000000100000000000000000000000003000000a01c40000000c50288000000000000020000000000001
  | 7, 12 => 0x2000009904880000002100a9000000000000004000004c9a8400000018142080000003004a90000000324c8200000000000000000000120508000000000000020000063416200000000901c400000000000001000002108a1000000000000003000008220a40000001043508000000000000008000001908200000008a9a840000000c130080000001b00a90000000000000040000000000000000000635080000003108290000000028552000000000000000000000000000c0000000000020000000000003
  | 7, 13 => 0xc018a40000001844048000000000090800000000000003000000000000200001004048000000000000020000000000001000004c0aa40000000d40088000000328011000000000000004000000502840000000d400880000001326a1000000042016200000000b18a4000000099048800000000000001800004310d200000000302c400000000000000400001826a10000000000000000000000000002000008020480000001b2841000000041012200000000000000200000150508000000210071000000000000004
  | 7, 14 => 0x8c0144000000000000000000022a071000000060055200000006c12a400000001205080000000000000200000000000020000000000008000000000000c00000240110000000058552000000000000008000000005040000001326a1000000000000003000002c824400000011801880000002286a1000000025494200000000000000600000d40288000000000000018000000000003000000322a400000000000000c0000300869000000036508200000000000000800000160388000000000000020000063416200
  | 7, 15 => 0x2002000000000000004000000000002000004100a200000000300440000001940088000000132091000000000000003000006218a400000000000000400000000000200000000000010000086a08400000000000000c00003020b10000000420022000000000000008000000000001000002304a90000000410022000000084028400000000000000c00000000000200000018c12000000000000000000000000001000000000b080000000480a200000002c824400000010435080000001a80a1000000000000004
  | 7, 16 => 0x6a014400000000000001000001a80b1000000000000000000000018020000000c93208000000000000000000000000000000008402440000000d4008800000000000000000000080e20000000091a8400000001605080000000000000080000611092000000000000006000018c454800000000000000000000690820000000c682c400000001a0508000000000200800000000000003000002c9a84000000000000000000000000000800000000000400000c212a400000000000000c000021284100000003040e200
  | 7, 17 => 0x800000d942080000000b24a100000000000000400000c21024000000000000004000000000000800006500e2000000000000002000011815480000002080710000000058122000000000000000000019443480000000000b08000000410152000000086814400000000000000000000000000200000000000040000005004400000000000000000000b20910000000600c5200000008a828400000010804880000000000000080000000000040000082228400000010d0088000000000000018000000104100
  | 7, 18 => 0x60000002054800000000000001800000000000000000000000000000006028800000000c6a1000000062101200000000001c20000000d81548000000000000008000036095200000008412a400000000000000000000248a90000000000000030000064a10400000000000000c000000c01100000000000000400000c421a4000000194008800000018260100000004101620000000c0a184000000000000000000012a4a10000000000000040000060828400000000000000000003088a9000000000000002
  | 7, 19 => 0x8682c400000018045480000000240110000000000000000000082028400000000000000c0000004841000000000000001000000b00440000001842548000000000000020000062115200000000501c4000000000000010000002c6a1000000000108100000000000000200000c1048800000000000001800000540a20000000208804000000000000010000003482100000000000000400000ca024400000010835080000000000000080000314d4200000000101c400000018105880000001aa6a10000000164d4200
  | 7, 20 => 0x820244000000006420800000000c629000000000000000000004210a400000000000000c00000000000080000264d4200000000000000800000c932080000003108290000000450d420000000000000080000000000000000000000001800000000e10000000c01aa400000000000000c00002108a1000000000000001000008220a400000000000000c00000aa2a10000000164d42000000000000008000018443480000002106a900000000580a200000000000000200000000000040000000000020000035055200
  | 7, 21 => 0x40000000000000000002c07100000000000000000000c22024000000100404800000000c2a9000000000000003000000500440000000000000040000000000000000005416200000000502840000000000504000000000608800000041012200000000000000800000d405080000001320910000000000000010000000000008000000000000c0000000000020000005414200000008401c40000000c50388000000132091000000002802200000000302c40000000060388000000100409000000036508200
  | 7, 22 => 0x2000000000000400002084a90000000000000010000009004400000000000000c000000000002000001641220000000840244000000012028800000000000000000003250420000000000000080000012350800000003209100000004600a200000006ca10400000000000000000003002a90000000000000010000000000002000018142080000000000000080000000000000000009004400000005503880000001302a900000000001210000000000000060000118018800000021082100000006010d200
  | 7, 23 => 0xc622a40000000d9410800000000c6a100000000000000400000000000000000000000010000000000002000004609520000000002082000000108050800000018a0a10000000000141000000084a10400000000000000c000000000000800006110d2000000000000006000000000001000002100110000000410d4200000006c8244000000000000004000000000002000000480a2000000003028400000000000001000001886290000000164d4200000000000000600000000584000000000000018000000002100
  | 7, 24 => 0x2000009502880000000000000080000350022000000082228400000000000000000000000000000000000000010000064814400000000604880000001326a100000001541420000000821aa400000001a42080000000000000200000634162000000000210200000001a050800000012a0110000000164d4200000006c024400000000000000400002288a9000000000000000000006480440000000160088000000004821000000000000004000000b02840000000140388000000000000010000000000000
  | 7, 25 => 0x20000000000000000000000000800000000000300000c2102400000018142080000000000108000000600952000000000000002000000000001000001aa6a10000000164d4200000008c0aa400000019443480000001a8051000000063416200000000b0244000000012038800000000000002000000000000300000841a8400000000000000c000021a6a100000004210420000000000000080000000000000000000086080000000000000200000000000020000108048800000018a091000000000000001
  | 7, 26 => 0x6a814400000000000000000001b28410000000260552000000000000006000000000000000000b26a10000000000000040000000000002000000000000c00000340a10000000000000030000000000008000000000000c000030840900000000001410000000000000020000002028800000020807100000003540220000000000000060000194434800000002c09100000000000000400000090aa400000000000000c00001b284100000000000000000000c222a40000000000000000000000000018000000000001
  | 7, 27 => 0x8422a400000001a350800000000000000000000180a200000006482c400000000000000800001b28410000000450d420000000000000060000000000000000000000000800000000000100000000000080000006434800000002a6a10000000000000040000000000006000000000000c00000000000200000350142000000003004400000018843480000003280110000000600c520000000000000020000000000010000000000000800002549420000000031a840000001814208000000000000020000042016200
  | 7, 28 => 0x60000104008800000000000002000000000000300000ca8244000000055150800000000000001800000280e200000000000000600000d40588000000000000018000026412200000004c9a840000001193508000000082201000000000000000000008681c400000000000000400003008a90000000000000040000000000000000000000001000000240a100000000000000400000ca80c4000000000000010000001c011000000041012200000000b12a40000001810588000000132091000000062115200
  | 7, 29 => 0xc082c400000000603880000003188a9000000061109200000000000000800000d50588000000000000020000001815200000006c0aa40000001084508000000024011000000000000004000008220a40000000000000040000000000020000042002200000004210a400000000000000000000040b100000004100a200000004c824400000000000000400000000000080000410142000000084182400000000000000400003020b1000000000000004000000000000600001842548000000034821000000035012200
  | 7, 30 => 0x84208400000000005840000000000000000000000000030000005004400000010d05080000000b209100000000000000400000000000000000104350800000000000000800000181620000000c012a400000000000000000000000000080000000000010000040102400000001503880000001b284100000000000000100000820244000000000000010000000000000000003501420000000000000000000012028800000013209100000000000e1000000000000008000018d0588000000000000000000000000001
  | 8, 0 => 0x4200000000040040000000000000200000000851000000000000008000000000001000000000a08000000001081000000000004200000000000000000000002a880000000000e100000000001420000000000000000000000000020000000006100000000000c200000000000000400000008688000000000c810000000001aa2000000000350400000000001080000000010110000000000000080000000038400000000082080000000010410000000000000000000000000000000000003080000000010c100
  | 8, 1 => 0x2000000041040000000000000080000000d4100000000022a200000000001840000000004a8800000000114100000000000000800000000284000000000000020000000000003000000020220000000000000100000000000020000000000000000000001c200000000041040000000000000200000000000000000000004200000000010440000000000308000000000161000000000000008000000032040000000000908000000000000010000000000002000000003840000000000b080000000000e100
  | 8, 2 => 0x800000000284000000000090800000000000000000000000c200000000000000c00000000000200000000000040000000192200000000000000000000000108000000000121000000000014200000000000000c00000006088000000000141000000000028200000000021040000000000b08000000000d41000000000004200000000030440000000000000000000000c4100000000002820000000000000040000000000018000000000001000000002a200000000003840000000000b0800000000000004
  | 8, 3 => 0x18020000000000000000000000600800000000108100000000000000600000004204000000000820800000000109100000000020a200000000000000c000000000000800000000000300000001002000000000050400000000064880000000000000300000001aa200000000004840000000000a88000000000d41000000000128200000000003840000000002008000000000000010000000000000000000004840000000000908000000000000010000000000008000000005840000000000a8800000000084100
  | 8, 4 => 0x8000000000000c0000000200800000000000003000000002c2000000000000004000000001080000000008110000000001a8200000000020440000000000308000000001001000000000024200000000035040000000002008000000000000040000000024200000000000000000000000a0800000000100100000000021020000000000000000000000050800000000000000000000000000000000000584000000000090800000000006100000000002c200000000035440000000008a880000000000e100
  | 8, 5 => 0x218200000000000000c000000003080000000000000400000000242000000000354400000000000002000000001410000000000aa200000000031440000000000000000000000c910000000000000000000000410400000000000001800000000000100000002102000000000000004000000000000800000000000100000000000080000000000000000000007080000000000000300000002082000000000028400000000000000800000000000000000000000000000000050400000000000002000000000a100
  | 8, 6 => 0x22820000000000084000000000000008000000104100000000000000600000003504000000000868800000000016100000000000420000000000284000000000000008000000014100000000001c20000000000000040000000000018000000000001000000001c200000000000000c000000064080000000000e100000000010a2000000000304400000000000000000000000000300000000000060000000404400000000000002000000004110000000000aa200000000001840000000000000200000000d4100
  | 8, 7 => 0xc200000000000000000000000000180000000c11000000000000006000000000840000000000000180000000000000000000028200000000000000000000006a08000000000021000000000028200000000000001000000002a080000000000e10000000000000000000000310400000000009080000000010d1000000000000006000000000000000000004a880000000010c100000000000000600000000184000000000000008000000000003000000021020000000004104000000000000018000000000001
  | 8, 8 => 0x212200000000004840000000006a08000000000801000000000000002000000000000400000000908000000000000040000000000000000000000000400000004a08000000000121000000000000006000000000000400000000708000000000151000000000210200000000000001000000000000080000000841000000000000002000000000000400000006a08000000000000040000000014200000000000000c00000000000080000000000000000000192200000000000000c00000000508000000000d4100
  | 8, 9 => 0x504000000000090800000000012100000000002c20000000001044000000000000000000000000004000000002c200000000003840000000000a0800000000000001000000000c200000000000000c000000005080000000000e1000000000212200000000041440000000000000080000001081000000000210200000000000000c0000000828800000000000003000000000000800000002544000000000000000000000014100000000000000800000000184000000000868800000000108100
  | 8, 10 => 0x4200000000000000000000008408000000000000010000000000000000000020040000000000908000000000c5100000000000000200000000000000000000628800000000000001000000002c200000000000000c000000084080000000011510000000000000080000000420400000000000001800000010410000000000000000000000000000000000000002000000008110000000001a820000000001004000000000000018000000100100000000000000800000004104000000000070800000000081100
  | 8, 11 => 0x8000000000001000000000000200000000d410000000000000080000000000010000000082080000000000000300000001902000000000000010000000007080000000008510000000000242000000000000004000000084080000000005510000000001a8200000000000000c0000000000000000000000004000000001420000000000504000000000030800000000000004000000000000000000003544000000000050800000000002100000000002c20000000000000100000000000020000000014100
  | 8, 12 => 0x20820000000003504000000000840800000000014100000000000c200000000000840000000000508000000000021000000000000006000000035040000000000000080000000000010000000188200000000000000400000000b0800000000002100000000002c200000000015040000000002a0800000000000000000000000000600000000184000000000000020000000000001000000000000800000004544000000000600800000000114100000000020820000000000484000000000820800000000000004
  | 8, 13 => 0x21220000000000184000000000050800000000101100000000000000800000004204000000000400800000000000003000000000c200000000000000c000000000002000000010c1000000000000006000000000000400000006a080000000000210000000000aa20000000002504000000000868800000000000003000000000000800000000484000000000000020000000015100000000010820000000000184000000000000018000000104100000000019220000000000284000000000050800000000000000
  | 8, 14 => 0x2000000000840000000008a0800000000081100000000000000000000000584000000000000008000000000004000000000000200000000504000000000000000000000016100000000002c2000000000008400000000005080000000000e100000000000000200000003044000000000208800000000000004000000000000200000000000040000000000020000000016100000000001c20000000000000100000000000008000000000004000000000000800000004104000000000840800000000000000
  | 8, 15 => 0x42040000000000108000000000000000000000000008000000005040000000000000200000000d41000000000182200000000035040000000000000180000000c5100000000020820000000000504000000000000000000000016100000000000000800000002504000000000000008000000000004000000000000200000000000100000000000008000000014100000000020820000000000284000000000840800000000000003000000012a20000000000584000000000010800000000000000
  | 8, 16 => 0x80000000038400000000009080000000000e1000000000000008000000000000c00000008288000000000061000000000000002000000000000c000000042880000000000a1000000000000008000000045440000000008408000000000c01000000000208200000000001840000000000508000000000161000000000208200000000000000c00000000908000000000000040000000004200000000000000c0000000090800000000000003000000000000600000000000100000000000018000000006100
  | 8, 17 => 0x8000000000000c000000000001800000000000400000000000060000000048400000000000001800000000a10000000000000060000000410400000000000002000000000e1000000000000000000000002840000000006a08000000000d41000000000080200000000000001000000000108000000000021000000000200200000000015040000000004a8800000000000000000000018820000000003144000000000000008000000002100000000000000200000003504000000000090800000000108100
  | 8, 18 => 0x28200000000000001000000000000180000000d4100000000021020000000000584000000000000018000000000001
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 51 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 346 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 346 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1755 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1744 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1755 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960))) (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))))) (range_split (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632))) (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 852 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 852 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282361924281219250299495996926722048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105020__k11_aux

theorem PEqualNP.Outside.V_meta_105020__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361924281219250299495996926722048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361924281219250299495996926722048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105020__k11_aux.upper, PEqualNP.Outside.V_meta_105020__k11_aux.lower⟩
