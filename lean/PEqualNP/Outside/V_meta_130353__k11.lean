import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130353__k11_aux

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

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x30303030ffffffff30303030ffffffff30303030ffffffff30303030ffffffff
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x3300330033ff33ff3300330033ff33ff3300330033ff33ff3300330033ff33ff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff8bff
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xb8b8b8b8ffffffffb8b8b8b8ffffffffb8b8b8b8ffffffffb8b8b8b8ffffffff
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb88bb88bbffbbffbb88bb88bbffbbffbb88bb88bbffbbffbb88bb88bbffbbff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x330033003ff03ff0330033003ff03ff0330033003ff03ff0330033003ff03ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x8bb88bb88bff8bff8bb88bb88bff8bff8bb88bb88bff8bff8bb88bb88bff8bff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x88bbbb8888ffbbff88bbbb8888ffbbff88bbbb8888ffbbff88bbbb8888ffbbff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x88bb8bb888ff8bff88bb8bb888ff8bff88bb8bb888ff8bff88bb8bb888ff8bff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_38
def pairsG : List (Nat × Nat) := [(32, 0), (34, 2), (38, 6), (32, 36), (38, 36)]
def r1sG : List Nat := [32, 34, 38, 32, 38]
def r2sG : List Nat := [0, 2, 6, 36, 36]
def mpG : Nat := 0x1f
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000000028000000284400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 4 := S_38.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(32, 0), (10, 2), (34, 2), (10, 8), (32, 40), (42, 40)]
def r1sG : List Nat := [32, 10, 34, 10, 32, 42]
def r2sG : List Nat := [0, 2, 2, 8, 40, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff0e8adfe93575c44758da60472023434002564a254c09b9
  | 4, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20200000203414000014000000000282c040000040400a0000000b41400000002800000028040000000400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x11e78c3329a30d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x47f2ae575aaa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe783c61f0e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 5 := S_42.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(32, 0), (12, 4), (12, 8), (32, 36), (32, 40), (44, 36), (44, 40)]
def r1sG : List Nat := [32, 12, 12, 32, 32, 44, 44]
def r2sG : List Nat := [0, 4, 8, 36, 40, 36, 40]
def mpG : Nat := 0x7f
def pool6G : List Nat := [48568228380672]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc4fa914785c1e5a461e037131135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2222000022011000000110000000000888c444000000020200000202001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb09a84e166883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fe60de7319
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e540fe152b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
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

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(10, 2), (12, 4), (13, 5), (14, 6), (10, 8), (12, 8), (13, 9), (10, 11), (13, 15), (14, 15)]
def r1sG : List Nat := [10, 12, 13, 14, 10, 12, 13, 10, 13, 14]
def r2sG : List Nat := [2, 4, 5, 6, 8, 8, 9, 11, 15, 15]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [15453510697986]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff6ea6544
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc30ee27c4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (34, 2), (38, 6), (32, 36), (33, 35), (33, 37), (34, 35), (38, 36), (38, 39)]
def r1sG : List Nat := [32, 33, 34, 38, 32, 33, 33, 34, 38, 38]
def r2sG : List Nat := [0, 1, 2, 6, 36, 35, 37, 35, 36, 39]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [41945288146944]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdea51488cba815beb6f5a4a5a7119739795226fa3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f3300000033ff00000000cc00000000f0000000f0cc000000ccaa000000aa00000000ff
  | 0, 1 => 0xfc000000fcf000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x592145821452174531645341432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3dc73fff8cc238c18800
  | 0, 1 => 0xe3308
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x29d53fc2a0d62acb880f
  | 0, 1 => 0xff350
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9b5b931976e5fe7b6ebc81c129f1a578
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (10, 2), (34, 2), (10, 8), (10, 11), (32, 40), (33, 35), (33, 41), (34, 35), (42, 40), (42, 43)]
def r1sG : List Nat := [32, 33, 10, 34, 10, 10, 32, 33, 33, 34, 42, 42]
def r2sG : List Nat := [0, 1, 2, 2, 8, 11, 40, 35, 41, 35, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 20
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xee7da54be6c3c5e6c7e2faf0c01780ecbbba077aba27dbcba940a056a3d018119d9c2880860d3cb87f92c80173b6a3165d1e0a4a4effd82b4144b9063ea4b75f2906bf9c28b672aa1e6fcfac1c8999fc
  | 5, 0 => 0xde0dcf38c9c930a0bda03d2abc0e117bbaa424b4b9e75b0cb4f5a5f588bebc247b039cff54429f0f4c77250b36835fef126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xb0b00000b0b30300000303f0000000f0ff0000000f00c0c00000c0ca0a00000a0a00f0000000f00f00000000
  | 0, 1 => 0xf0c00000f0cc0000000c00f0000000c00c0c00000c00f0f00000f0000000000f0ff0f00000c00f0f00000000
  | 0, 2 => 0xf0c00000f00f0000000000f0f00000c0cc0c000000000000000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x408c141882a491222441067420c5045bc62443dc24434624411824590464208ca4490624410e6429062420c404188204
  | 4, 0, 1 => 0x59182445062458c4145cc624
  | 5, 0, 0 => 0x820e22502c8312010411900418948820dc259208312a08311956820c4a820c4a5410620aa093189408188288790625
  | 6, 0, 0 => 0x410624
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c31c3c34c34e3c1823cb3cb
  | 0, 1 => 0xe3cc34c34e3cfff034ffffcb
  | 0, 2 => 0xe3cc00fffe08000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff3553d7fd70aacba228f280
  | 0, 1 => 0xffc820d60aa0ff003ffe0fc0
  | 0, 2 => 0xff0d40feca8000f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf465ed7eef6d2fa1e8f2baeae3443c2be1b2107cdea57f88d27c8c12d0ea60636306527d5c275ef04b5faed73869959f0edadb010967646e
  | 5, 0 => 0xf14aad25c26cf6d0b1a546b7a82f04c7859934fd5e0d94a04f517d914d45e4873869959f1ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4010085100021000a1000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24ad4681200
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(32, 0), (10, 2), (34, 2), (12, 4), (14, 6), (38, 6), (10, 8), (12, 8), (32, 36), (32, 40), (38, 36), (44, 36), (42, 40), (44, 40)]
def r1sG : List Nat := [32, 10, 34, 12, 14, 38, 10, 12, 32, 32, 38, 44, 42, 44]
def r2sG : List Nat := [0, 2, 2, 4, 6, 6, 8, 8, 36, 40, 36, 36, 40, 40]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc35f6814a77d6b6295235cd4
  | 5, 0 => 0xadd82a4b5fba8dea528307633677dc1a04656b02
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aa0001540000015400000002aaad50000005555aa000000aa0141400001414222200002222000000000055
  | 0, 1 => 0x555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x216544321432104
  | 5, 0, 0 => 0x832155783215032154082164073214
  | 6, 0, 0 => 0x83214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc725036b8dae36acb851d8000
  | 0, 1 => 0x3f25
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00d3f03ff2ffcb00d3800d803f
  | 0, 1 => 0x3f00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 18
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec9d8a3dcea7ef4ecab7b305c59b7b69ba8b1925a65d76a89cbec01e8fddffb58bedc36c80b394d57541cbb3662cfb1260131ee34ea123bd4a21cfc93713f791180f5eb108a8b586
  | 5, 0 => 0xf007c948dd72ead4d97ab5ead9456f18d2ed3719c59b7b69c44c091ac28cd7a4ba375f739b4ce1c87bc1298c72c78a1561d03a913ed72c813743dafd1b93d66012a8842b0fd73424
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61028510200002000010a1010610100000851010a102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x871572465324113210
  | 5, 0 => 0x652555555266665565
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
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

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(32, 0), (33, 1), (10, 2), (34, 2), (12, 4), (13, 5), (14, 6), (38, 6), (10, 8), (12, 8), (13, 9), (10, 11), (13, 15), (14, 15), (32, 36), (32, 40), (33, 35), (33, 37), (33, 41), (34, 35), (38, 36), (44, 36), (45, 37), (38, 39), (42, 40), (44, 40), (45, 41), (42, 43), (45, 47), (46, 47)]
def r1sG : List Nat := [32, 33, 10, 34, 12, 13, 14, 38, 10, 12, 13, 10, 13, 14, 32, 32, 33, 33, 33, 34, 38, 44, 45, 38, 42, 44, 45, 42, 45, 46]
def r2sG : List Nat := [0, 1, 2, 2, 4, 5, 6, 6, 8, 8, 9, 11, 15, 15, 36, 40, 35, 37, 41, 35, 36, 36, 37, 39, 40, 40, 41, 43, 47, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 3
  | 4 => 121
  | 5 => 1213
  | 6 => 1354
  | 7 => 325
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe2ac7f289bd999b876271b5b
  | 4, 0 => 0x802043fe7f5f575a7b79f02c7ae2cfa3779933777558d494743bfc386d6f1fec6d63eda46cbfa22b6b65b38a68c73d5e664e2ee0662373cb6183a43a603d08365ed2d85c5eaafa9f5d6d3e995c240e335b9a63315a0d23905524a270533f5f0e526f7994509940824d8c60c24c71edd14b91115f4746ce404459770c4333f88a4263b56e3ec3cd763d4b86253ba397f53961807b380b4d3637c69bde3732919e36a11d5c34a45afd343bfe6632598f3a305e9c562ca9142a2ad9b20f2a9fb670284d327f2825bca827d4b6ca200e92e71e90d4c41e0e871d1cb15ba8195b2aff1535019b135244d712e5dbc90fc471d90783fc1106ad3e7404b4605f029ab422
  | 4, 1 => 0xfcc1e104fa832f37f77208cef70a99ecf607d8f4f563ec14f40670cff3f29abcf18854c6f050b467ef719bdeec2d1ba9ebdb70fbea1ed895e6b9fb41e5c0e595e3bdd939dff17a8bdde68f6bdb914fedd8d3fbc6d82fb04dce90297ccbe8a368c2c5e02fc168efa3be3e2ad4ba97deb3b80c0ee7b640444fb4d61475b17c353aaff95b81afc9852eaa09239da78e6282a4c9be48a4a0d9daa4402409a2f88ea79f636fc39d1c39ce9c5f39919bffe60d9736290d9711b8099288666d91206fbb9057301f8cc4650389e42fca8866d9fb8433b4ba8245be6382004d1881eb725d80a50fbd
  | 5, 0 => 0xd23b8f40d1fa9fa0d16a48c0cfe9aa60cf86b9e0ce4c7e40cb7c8ca0c84628f0c4fb3330bb2c98b0baeec770b726f8c0b567a420b315f1e0b03e4400a9c54ce0a7fc9a60a350da909a8a97e09a3ee940941f5fd0905854f08adaf7e0881317f084735e00830136f07b6bec807a2e8c1079ee3ed0703c00806ddb2ad06cfb0b906cf0cf806aeb6db06a9a9c30686bb4c06634491060f9f4405f7c8190589e1b9053e35be0539280f04d6e667049ae612047dcff4045067c303bea9f903ab1aa3038582d50384ae5a0381a5c1035a0bd803344e75031ffac102b1f4ec027441170230fc350218335101de37b201a355c5017012be012c867200af94ff00110876
  | 5, 1 => 0x19fcdcbd198111a6197e2392193465c91928b4fe19282d88191ee2aa18df6f9e18d3664118cb528d18c10cb218b6b351187740df1867fb24183eee621827d69617d5946b1799244f17725fca169a677e1675dc981602535f15ea37e515cba57c15bfaff015be83a31594e8101591a9dd156e1b4e1564369a14f95c4b14e50f8014d303ef1482e1761457ba43144f26e114489ccc143f2c131426294913cf6cf312ddcf5512ddbfca1217eaa511f3a64811d5f0341192c3c6116c7d3f1162828a1132cc0510fae6d210ab93c8103ab46e1001f6ae0fdb30f60f7400170f4519140f2bb9e10f0296bc0edbfd910e250ecf0e21e21a0df98c0d0df1c1410d666ec5
  | 5, 2 => 0x258862522565d3d0251f9e8624b02cb824ad50b2247700552461ea602440554e2427eec1241f4dc92401bed423fb88f223fa7b7e23ec887923a9c1d423a2d1e3239a9c01230ec8c922ef3d2e228bb5b821c1ee4a21baba2521895d02212a0a1520e3fa0720e27c4e20c261c120a5498020a487952091767020897cc5206be1d5205ddc19204488602037fce8201febc9200dab3e1f6e5f8e1f485a491f16b2001ead318c1e8492181e4dff941e177e9b1df8ec321ddf55f21dcba0801dbef0931d917d501d5b1b9c1d1cf7ae1c676d541c2781d11c2529d81c20784b1bd4781e1bce423c1b85f5e31ae182131a940d501a797e201a5e6f021a33992e1a20ecfe
  | 5, 3 => 0x30f29fc030cf32ed30ce91d330a4040c309c40173098805b3066414c30658b1f302e43bd3023fc8d30144b362fc4fdcf2fb77df22fa2236e2f32efc82eb16d0f2e98bd862e8920662e7c632f2e43f0d12e1f74712da146092d8a499f2d4ce53c2d1ad6fc2cbfc9492c6070cd2c4c947f2c48e3942c46dc782bf8ce082bd7088a2bc7e2b72ba0a6d62b9c47322b8300402b82724d2b6725d92b3d9c292b3d48742b2354ec2b1f2bf02b164ee02ae5d6012a7e95e82992ad56297ef80c2977c6f728feb5b028b6c37b28a22445289eeecd286ef9612837be2a27d0c35d2767b76c2718f17b26ee303726de79bd267d0daf265bd9b025c593be25bbe2fe258f4787
  | 5, 4 => 0x3ec009ab3eb2429f3ddbcb6a3dd1995f3d981e413d7cb96b3d7c16883d4b86253d2a12e03cea16ec3cda53d83cd43b793cc5caa93cbe12fb3caa2d903c7a57cc3c645a853c2e12be3bef62593b16e4723a81bde53a791d333a2f39813a0e01b739e087ec39cf29cd39ab8c20396cbf2d396152613932c38e391f78d138c54d8b3874fdf8385b8a7338514343383e154e37f2448537b7d046377acc0e3684fbe93679014e364cbb27364287123611599e35ce8cbf35b7905534f764083475caaa3400cc0833c21ba333b5e36a337bd658336e2a7133454b113333090c330f2bb33280de7f31fd468e31dab0463190c0d5315b5ffd314ed42f312bfc6630f7a677
  | 5, 5 => 0x4e66cdd74e4cd59e4d7092424d1ae3d84d0b91c84d072c984cc2a72a4c79393c4c72104e4c54acad4c2a87a74bb88e574bb436514b9d28a84b169f5c4abc3ce24a7377514a6382f84a16b0f549f675f24952ca72494202f648f9531e48f6380048e2de2d485dff1f47e98189476f0dbc47625a68474163c346ffe4d14659a8fc461110f24609122045aa7ac645aa002145a4e71b45342a7a44f3115f446615f744131f2e43e13b1143cd92dd4387380a425e4af14251eb5b41ec23294131e2eb412583bc4114bc404110a51840df0b4340dd156940c75f8240b5977740a87eca40969340400ff88d3fd5bd5b3fa812c43f9bc1bc3f64d6b73f3008ae3eea7a0b
  | 5, 6 => 0x5e5834fb5e48aeb65e18ac895de24ad55dce86b45dcce96e5db975025d8bc5ab5d4e43625d2bf7f85d1482495d063c9d5cc3c89f5c8bbd4c5c4c652f5ae092cc5995a5f9595a957a58f9c7dc58cacfcd585cc3a4585c3c2f58592a6858333e975823cb6c57baf84757b67e13578f9802578a686656d580b4566738425664e9e4564d0ba356313fa3562e2c78562aee455622bf1e55f183d355eb65d3558c2e4c55562e2f553dbaf0552db14c5503bf5154dee97c54d2fccf54c7cd3354ad58825481f3635452333b53f4293353a7bd1152e983985290c9ae512699d4507faf23503f735b502be3b2500d447f4ff684b64fe34b004f48e2554ed546934e7e3d65
  | 5, 7 => 0x6d93b6056d65e57a6d2a92876cd48c4e6cbebe996c09a1866c093b316b923ba66b15d7826a36a4196a366d8c69d2a90c690cd52568fa932068ea98d268b6ee9168b09d33688b6ab8687dcc246829628d6804e8b4670bd9a166f7583d66e308e966c91ee36675f56c66436e3e663a2c896620ad4a65aeeebe65a06aee658896b5656cc0ad65666f4f6533835364fb2ec864f10f5564c133296479abe5644037066422733063464a94633cd9d062b35da6622aa4bf61b2772e61b1394e619d4e8e614192286118b5936105263d60f3110e60e50b5260deb9f4605c71fb600969165fe3c4c95fb7af1c5f5bcfbb5ec6ff6a5e92309a5e80ef035e5e86595e59fa1d
  | 5, 8 => 0x7954c2f278ea434678e7336878a81948780af89577d9ba8277b6c06877b4dd2d779fc605777b5520777abc857752605f77401e5a76f3cf8f76d82f2c7651d32176397b3875b07fbe756cd9d37528ce1874f5d5cd74f1d28374b1195a749feef074733938745f7e0d7436afd2743681e773fcb43373f9bedb73cee3a873af38bc736d21867344437f732f0b0d72f8d13572deda3272b65b7a71e8189771975eed71563cfe70edf83870ed708570ecba5870b8b16e70b7bfa66fe24d2b6f773fe96f75d3536f6efeaa6f63914e6f5397006f4ab1776f1d5fd36f199b616f104f9f6ef1a73f6e9008e36e70b4f46e5724d76e2875426dcdb1a46d9fc2a46d9a0763
  | 5, 9 => 0x83bf328183ad2b2a82f78f5982e26dec82d9bbc882aaf1978285679182709978826b2b388219203f81da886381a3b42e819beb798189ceb98155948c812399a18107270880fe78ee80e6ec0580de297080dd381980d2dff780ce79be80034ba77ffe1b1f7fe4071e7fdc99c77fa509d77f82ed617f49a6607f20adff7f0863f67ede28a47e96a4e47e8632817e66c1ee7e5ca9457e25b4927d5fd73d7d0ade767d09ca1c7cdffd947cd262d97c90adb37c6af4f47c6400597c616fdd7c4b2a9c7c4080cf7c277b607c022d0a7b8adb887b718a357b42b51b7b1b024d7b00ee4c7ae3a2307ab527367a99fd957a38e66079c4a5a3799fb3c8798307c27961cf63
  | 5, 10 => 0x8f99029d8f6d9bf78f23b4aa8f12e0058f056c9e8ef12dda8e8608008e37fc268e10280f8dbb0c5f8d9bfa2e8d2ce9c88d28db0f8d10f4aa8cfc2f088cf8f0d58cf2ee298cc3cc0f8c9264a18c61cc578c5a05e88c3281558c1586e38bf26abe8bcc2ebd8b9f81638b838eb38ab959a88a9de02e8a74e2968a361e8089cf33d489b7156f897d6739894b6c1a8936e13d8913efc5890026ad88f811c388d98041889043fc8830925d88047c9e87f63cf587daa82b87be92ba87ae0cb4877879ca8776ed168746f99e86db470f86c3eb9a8689effb85f938778594fd8e851dba6684e3adf4849a4e6784983baa8475898f84644f22842cbf32841d0ddb840be468
  | 5, 11 => 0x9f1c9ac59ee0bef29ec4ff879ebe73de9ea063ff9e12f4e49de454a79d9f81059d93b2b09d79bb689d4bcc879ce3bf1f9cbee2519cabfc1f9c645c199c543ce69c144d0b9bf797759bc393619bb54e4d9ba5bc599b8f35b99b306dbb9b2f2e139af3366f9a961e739a5a20f19a4249c69a19d3979999913b998768d3992546ca98ba6dd09876160f97d328cd9732b3549731ba7896d4aa439655e423962e8f5f95666bfa9526378b9511dbe095024d3794ef062e94be75619442cd99942894e79412326793b0d569937875a392c5efb9927d93e591b0906a91993ee7916d52e99127f9269125587990fedf8a90f27f9d90e981b290e387cd90a2c853904c6c99
  | 5, 12 => 0xab14b6f0ab046d8baa99039daa53dea6aa3a0248aa302468a9f42878a9a6afa8a994045ea981c259a92f912da924f46fa91299f1a8b61b27a8670c1ba8534cb4a82fd61fa818a5ffa7dc6d82a7a92781a79857aaa7909ca5a6f2bd59a6f2463da6ebba94a6b9353ba6802190a64c6c66a5fdc322a5ccc7bba5cc294ba57d4db2a56ca09ca565a4e8a549bd20a521ee2ca50b4144a4f61575a4d1c002a4a0d9daa459eacfa4156f17a3f0da17a3d8f9cfa34cbd4da336aa00a310a24fa2f52572a2754c67a26f907ca20eba87a1c6d7f1a18c5576a17ac769a166bda8a13b2d95a08868cf9ffd4b389fe166a39f65e0f59f638e829f5f012e9f5ef2539f462ec3
  | 5, 13 => 0xb605507eb5fc7588b59c7171b5750634b54d8de5b5393358b52148c7b50848c5b507aa55b4edcdf7b4a125f2b41d397cb3ec876eb3c84f75b3b1f13ab38275a5b327122eb2d2688ab2c64a53b287bce6b26748feb2620048b2216f2eb211d1ffb1fb7646b1e904ddb1982e5eb1665eefb13fd3bab1115729b106c439b0c7d680b071b5ffb0404172b031c12eb0252ff3b01f7256b0197097aff503baafea7d58afe2c1b5afc9852eafbf0cf3afa48f0caf905716af3415e3af0353cdaee95571aeb7d9c3aead6846aea7d29fae8ad230ae24d236ade445a2adc3d6efad92eb9ead8a1ca4ad53bcb5acdb020facb941c8ac66d4edac4cd6faac3677dbabbf40b8
  | 5, 14 => 0xc20289f6c1a9ef50c1a2ca08c19d55cbc19a42a0c16558a9c15e0693c12c12c1c117f3c4c0d8d572c0d6ce56c09a928ac096e56ac07d4b86c03771b6c03490aec0167f42c00f4258c00a1c9abf25fe62bea55cbfbe672bc9be29bc3ebdf91ba5bdea7fb4bd8ea78ebd7f2509bd1f7124bd17dcecbcce6ca8bcc56f95bcbfb136bca2d123bbcbc214bbacdb53bba2b7c5bb9a32b4bb795aa7bb5c99acbb5458e4bb28924eba9e4907ba2c7214ba1c4c2ab9ec8147b9d54340b9d2e3ffb98e2a70b98b826eb9758352b93cbd14b906f233b85004d0b83adc76b832b54cb817c40eb80a2b00b7eb53d6b766b95db75f5e65b71b026ab6cc1dafb6c0aa71b644f32f
  | 5, 15 => 0xd15d112bd156bfcdd1094456d1060623d0473a6fcfc257a5cfbdf669cf638fa7cf5081d5ceecd0dece42b929cde0ddc9cdcd78c9cd8bca67cc9bc4f0cc776b6dcc535df6cbc17ed9cbbf8514cb4b3e36cb4088e1cb27bd3ecaedc19fcae85c5dca474afaca3236b8c9d21fc1c9ca9c81c9595977c90aaa2cc8e1517fc8a8b195c840e355c8353bedc82fefd5c82b7fa6c81ce2a1c7cba89bc7c65805c776757ac7534518c74964f4c6bef4ecc6927cdfc6784086c6568374c6480540c6157273c5bbee44c5ac6bbfc58240eac55e83b1c4c71920c391ce9fc3699d25c3692193c311d63bc303d07fc2fa7688c2c07ae9c2702c46c26d092fc259b8cac241a212
  | 5, 16 => 0xe1e8c22de1d471fde1aecdb0e09e270de007a94adff7b082dfe63067dfdf732bdf9cac86df9c4b07df5021f6df3a1d56df32fb4bdee73055dea6a2d3de7fe4dfde7da53bde781bdade6e85b8de3d18a0dd5826b9dd46118add325c18dcc727b3dc95c875dc937d72dc8d2c14dc47991edbe03e1bdb1f91f0da8af317da8a5e46da8593afda52b142d9d73fc9d9c31af6d9be8b32d982cc04d9334cd9d92e54bed8fd65c7d8d3fbc6d8662c82d85a5806d818148ad814a70dd7e2e9ecd7db9ab2d7b8e9b1d68cec1dd6795c1dd623fd41d60fd1ead51d6587d4afc420d499e0fdd46636bcd45fe55ed40e08c1d3af5864d2fcc44cd2f24b3ad2206e20d190bb6c
  | 5, 17 => 0xf18c6124f17eed0df16c82eaf153810df13ef119f12431cbf0ef1a53f0ea4ebaf0c21b95f09f7154f02d2b06f01d0fb0efcc5606eebbc822ee6f2f4eee438d4cee1afb6dede36d10ed407101ecc33075ecbca55bec9c7c70ec0735e8eb9db1f3eb831a28eb4f10e9eb3b75f9eb1517f9eaf72a20eac6ef4deaa457c1e9eba172e9c2de9de99d78d1e9546ab3e8d63580e7ffe450e7d98c89e7c9f33ce7939188e7499424e741cc0ee71c22eae6d0b57be6b2c33de6a41444e5c0e595e5c080c7e508184ee4d91b36e493a4dee491d97fe48f5ea5e4602908e3bab0a6e3a710e6e3534411e33025e1e30e2f43e30bdc2de2f9f07fe2f62a42e204867fe1f169f5
  | 5, 18 => 0xff7786d6ff4e106bff20e38bff1ae3e1fefdcd7afed67952fea1c642fe5135a3fe35fddbfe331238fdf45ad8fde5e5e4fde2588efd9cc703fd8a84fefd787675fd373cd6fd0dbe02fca003c5fc65067cfc29e6fefc04179ffbf86762fbf5de14fb0b815ffafb7ffefae9d4f3fad932fdfad51fabfa7023d1f9eaec9bf9d6017cf9b562d6f95aa333f959f1a7f9517881f94ff966f8d420def8b9e485f8b1e5b3f84b4d9df7f99cbcf7a231a3f789ba0bf74a4020f737e2baf6f39cd5f69c7604f670d402f64d6a50f5f61a2bf56f804df55d3e48f4db8e7ef46e5faff35997c3f34ddefdf3437d7df2e887ecf2de3aa9f250e657
  | 6, 0 => 0xd673d650d4235050ca0a5620c5b395d0c562f910c1b28770bbfff9f0b7f49000b7744c70b31ea9b0b2c56a00ad475d80acd339a0ab4adc30a89dce10a74b1cf0a7363370a350da90a11b0e409fa676509ca2f7909c0e0870990187c098b4d37097d0da60968ea90092c53fc08e9c98a08d508a408bc714b08a18d320887678407adea4007a136580788c3130761e90206e56bde06d7b5b906c7cf5b067a07640651032d06232e6b05e5b50005c6457505b34bba05a6c40f0589e1b905629210056137be055f0043050397dc044b1edc03f1efd203ded50402e789ba02b95682027cfacf024cf25e023e8058014fc6f0012b009400edfc5c007e1eec00345dfa
  | 6, 1 => 0x17933a7a177657c41765c10517468ce116e9d31016e96b4a16dcb762169d6a0c1603506515f226d115f0710615a6fd3f1564369a150a2aae14dd937514888013144f80bd143f18e61435616114262949140b6af513f7b20113c8488013953926138805581337fc1713277b491304ecec12e1f4791290b4cf1262545f1261b5ef123eef5e123c107011ba513a1176efe11141c38710e9b801109c2655105f4338105e9732102112421015036d0ffa72b80fe6b86b0fa10ebc0f8615460f7c6e260f3319780f051d200ef839870ed35d450ecf7e430ebd3c3e0e9f36a90e6e8cc50e4895e20e4075420e21e21a0e10540d0df09feb0ddf9e9e0dbb5ba00d8fd8c6
  | 6, 2 => 0x2185dc322168edd52134335320feb93e20e8553820976a3f20940e15207d4491206be1d5205ddc192037d4601fed9efe1fc126441f9ac4421f608e4f1f5c95901f57c60f1f35f3c21efcd5a21eacec641e8492181e50ccdf1e429d8a1e1cfc8a1dd757201dc144821d917d501d8e9c481d76565b1d5b1b9c1d43eef41ce9aed01ca526cc1c9ad84a1c7437ad1c353e581bf58f361bd43f0d1bce423c1b9a2bbf1b205ed41b130ee71b0ac53d1ad010b41aae3e671a74ad3d1a6c6a511a5963931a28784219fcdcbd19e066be19d207ad19929150195a4f7b195302581919776318fcc35f18fa38fd18f440f118d3664118bb7a531813ff211801c43817a8fffe
  | 6, 3 => 0x2d5d0ea22d4c41cd2d3fc5182d12d82a2cf83e222cca1d522ca97c632c62f80d2c46dc782c252fda2bc6c4902bc164112ba4da732b249a942ae5d6012a8e38012a7fcd882a79b6a92a0b91be29ce8d8629bd076e29ad69902988f4a628cdbc5c28bd821a28a5170a28725cfc284267f728384469282fbf582825f1f827db42b227d9ff0c275e33b027421708272ff80427183daa26b5e28d26b1d8ce26a0d28e269ce539267f611c25f8b0732565c53425157a3825013f4b24e5917424d26d8224ad50b224a6d43023fc52c423b08f0e237b1c762315f9de22ca52e522a4b1e5228bf969228b1446226b11fd223366b8220dad7421de4b0821cebffc21c66de1
  | 6, 4 => 0x39086d2738fbd88938d3c33b3864d26a38570b7d38355f58381418c037afc4ef37a4360f37409180371896cc36dcd79e36a8525936988b103644be3b363b1350363ac39f363393d135f1639735aca0203580764135745e4b3500c66734f3aad534d589233448b11e3421f46e3418bfb733f40b4633ccde0933ada9fd33823fd733392e533328098332f201fe32f0c30232bb7eb732b778dc32805f393205e4bd31f0e67931e4c3fd31d73ed531d28d4d317ff37d317c85df3169ae3c315cb0ff30ce91d330a95f2830748fec3073070530698f8d306555bd30378bb43023d6422f8deeaf2ee329432ece19442ebe37682e7d5f9a2da146092d9d46672d930bea
  | 6, 5 => 0x46ea4795465417d646327c21462df3484625a08e45ff15d745c9a95745c70ab4454772e04508c8af44ed9d2244bf25da44ada12e449ae759448b343a447f29e643f40ddc43f3027443b395bf43324c7a4309ad5d42b8395242afbb074299dca042818b6f41cef757417aee894114bc4040c8f14a3fdd0ba53fd17cc53fbbd1853f141d0d3ef37c1e3ed5990f3ec5d1c63e4d75883e26948b3e1eaa4d3e05356b3ddabdf03d95d1eb3d4535a23cb9bccc3caa2d903ca7f3e73c4f3b243c413bef3c30518e3c188d413ba04c273b98bac53b6df7fb3b502d9f3b26d2b43b16aca33b133f053b0ef93d3a8c67b23a3f46a13a2920ed3a098120393b917b390e6166
  | 6, 6 => 0x538378885329f93752e0729352c1505752bc4f2c52b71c1a52928e33527ba213521b7c805202ca43519e13445142afcd513a7c3251356abd50e217015084d2bb5002e8814f9c4ea74f9403b04f3effe94ef7528f4eedcebc4ee66cbe4e7e3d654e445a544e19fc474e15e30c4e0d0b184df319894dd8f1704da83a984d9be9ba4d33b3b14cf47dc54c74ffcf4c4688874c12ecb84b76ed7b4b3bdcfc4b16e47c4b110c1a4b03e5874aaed2254a9f15074a9409a14a6f9d344a5e187b4a5cd46b4a4ec00f4a16b0f549f357ec49ee35ca49edb35d496e4d0c48dd25c248836b2b4872c294483a6e164829ebc5480fc61747e8534847db72e1476c9b1746ef3820
  | 6, 7 => 0x605fe2c7604451776033e78f5f7f8cde5f7a2cb35f63c78a5f5dbe9f5f5a376a5f4ea8085f3bcd5b5e81c4ba5e5077f45e11e6f05e0f9ac35df55e6a5d9e628e5d9a396e5d6620b95d44922b5ce86bcf5ce2dfd85cb99cef5cb25ab15c98bfca5c2ffecf5b8d1dd25b3b1a985abfd4e95a8973355a882b585a6795f75983f2985967c2e85966bcbc590f5db758fc99d558d3cb9c58bcdcd0589511a858333e97582f2b455813a91258110a6f57c2344057a8497457945add56fea4e556ab841b564742fd563a51ce563970d35625c89f5601bdda55d5814e55553ec0552f9ff25521c47b54c2737d54a1ebf05476e2685474e47a544ebf1b542e2790542218bb
  | 6, 8 => 0x6baceb596b7f1a696b5ba5a86b15673a6add048e6acf9da26a98714169fab0fc69c3ac6269abf4ca69a63b1a6941f367693ccc6269359069690e5499690cd52568fa932068c3667268bf73a2688b6ab86886623a687dcc246814795068142d9a67acd394672002f56718a58466bb41d166b5930d6678274b666b8e20663472cc6622a52065f8aa3d65760323656e6e646569ad826523195664e3a188645d4585644cc9fe6437be47641b4c9463edc54f63d65d6363d3333063cd6f5e6387faad6369aade6351d3b3632fc626630cc18962ced27662bc853c62657a41625fb24961ff62d061f5c0996190f0196141524a6105263d60bf0399608e5a0f6070ebc7
  | 6, 9 => 0x762a30227612fa0b75d782a175b7e1547569c64d7553144e750b2ff774cb340374b2041f74af79fc74726b0b74570b267449beb8740aacf074096f1073cfe83273aa32df7377f23b7372dd2a7344437f732946597309035472f8d135728d54bd727e0865727de74a723fd76f723f1b1a721937e572055ae0715e2f1b7155c10c7147175070ea665c70cb5ef370b6bc1b70b06abd705243b77041c0067040a7476ffab5876f8ead546f77ea836f577bd06f5181c96f4781906f129f876ec688d96ea190fe6e8cd79f6e61b9826e059f626df6530a6dda5ec46dca1cbc6db822146d9609f46d91828a6cce0bb16cca97686cb195b26cb0e8486ca9fa8a6c97dbdf
  | 6, 10 => 0x80de297080245e7f801d70c18006dffd7fad61757f8cc0867f80ab407f62b4217f5cc8487f46afa17ee7a6677edfe7cc7edcbf187e92fcda7e4e20917e4313d97dd7502b7d67b6d87d5f66f57d31d4147ccd03947cc86b287cb5699e7c9fbc7a7c70bd9a7c6409b27c4274a67c1ba1ea7bcb59607baff10b7b8b5d6c7b8aa2b57b718a357b6688e07b6395e07b25ac1a7b0041627adafec67ad061f57aba9b737ab527367a752b427a6073d47a4ed0b279d8852979951cf1796e87d978ea434677babf4b77b3ad3d7753648a774fad62773930c1772f8192771968eb7715564a76dbe08576db1d4076d82f2c76ccd83976654c4f7656d11176397b387634a673
  | 6, 11 => 0x8cb2471e8c9a1bf18c977a618c6d950f8c3701138c1cdb658c1495b78bacf8b48b8315ee8b48168d8b1e456e8af75ce38aceb8458a9f430f8a877a328a74e2968a612d248a408c3589f7fbc789b284528928d2178925e04089139c8c88fd16b988fab27088dad8c288bab67c889245b9887ea62e8851a535882c043587848a6187659d5886dce9bb868500fe8663bcba8627c7f686271f0d862489c3861ebc8f8596e01b8522169284d713b184bd461284404e59840be46883a82ed68352bc0d831acfd78300bbd682fcd50682ed4aff82e26dec8249247e821bf4bb81f3a0e381cd1e2f81c1821181a2e739819bce8f8180a3e88155948c8150208380ee4d9b
  | 6, 12 => 0x98a9a4569880de4e987f61ab987e1882985b14329818a1d497d328cd97b7a72297a4b185976c164d97379c19970fed95970745cd96c431689669308f9655e42395ca5a1c95c6ffa795ab4edd95ab289295a07ec59599b780955d82de95510287954fc51b954c501f953b45e19521500294dd9d5394bacea794246b8d93da3f6a93caa3a3934bd77f92b4c0e8927d8a18925df78b925650e192516fa291ea4a5d90d7c11790d5e1f290abece49082151d902dcd7c90237de08fe839a28fbdd8338fb1d1178f76baa08f12e0058f1046f68e8608008e69e9b98e51d0798e3be9d98dd3372e8dce9b868dcd129f8dbf96b98dad959b8d7e08278d73380f8d650138
  | 6, 13 => 0xa4e38ca9a4d602dfa4c4559aa49b6f5da4977c21a4907e17a45f851aa3e48480a36816dea3332d5aa330ebeda32f31caa289c070a2869209a24d1cf9a21ea5b1a207d7eea1f041f2a1e1b415a1da96b2a1704155a1279e77a00bc0bb9fd7adf39f8110d19f6ab3669f1d576c9f0c3b679df0eca19dbcb1a89d8cbd289d6538959d52e1579d3204329d0d29209cd22ebd9cbee2519c888f039c41fb829c3ea4dc9c3b81269c1938909c0c4e399b87075a9b791e359b4ff8989b33da859b1ea5e99b01eb149ab9823c9a8397979a682f619a32dded9a1089eb99f15efb99c2fb3c99abb96b992db4d9990507cd98bf8ca998b9cb4a98adbc7598aced7a98aa4ed7
  | 6, 14 => 0xb255c076b221adaeb20cfc4fb1fbf78ab1ef0574b1c9b71eb1c53762b1a8cab5b1563b22b0fe3fcbb076c7b5b0631f81b034a839afd6125faf8389a5af170be7ae966fb7ae8418a5ae7e83c7ae1be28dad9adac9ad99f853ad9103ddad675019ad5aa229ad4b6c31ad4ada1aad1f0b18ad18205cacf73a6bac8e6261ac7aa112ac773d11ab8006afab55f23eab518f67ab512a96ab4c8ad7ab27e7adaae7ebb9aa01a6dda9fc634aa94c0af5a8e73a75a8d2eccea8549e0aa7e86e84a7e5cfe1a7bae2b5a7ab6a4ca72b278ea6ccb725a6b40f0aa67f552da650439aa64b7abba63f5939a6257e60a5f7f6b0a5bf7563a5927f4ba563bd27a4ead9a6a4e60e66
  | 6, 15 => 0xbe960f5fbe83ec25be78a512be5be600be56136bbe2defa8be2cd49cbdf8ab5dbda0cc96bd4e88cdbd3900e2bd05f545bca2d123bc865b24bb7766eebb69a65dbb3c566fbafc5a7bba9e9dc5ba4e1ae6b9f56a07b9e8d267b9a11e6cb99cb93cb98c70c5b985009db8fe0ec5b84cf1a5b843a17cb832b54cb824fd7db8245f0db80346e4b7fea5c9b7f046b8b792c4b7b7625c80b744529db6fe90b7b6efb193b6a46224b64cecbdb6189adfb548be64b4faf66db4e204d6b4c7c63eb47ea4dfb47c2ccdb4218f70b40974d9b40686c5b3e48b38b3dad92ab3d2fd2bb3b2d4dcb3a247bcb379d18db3172bb2b2daa725b2d2688ab2af4a5ab282bf34b27df39b
  | 6, 16 => 0xcbb45f99cb716e96cb40cf38cb2974decb27bd3ecaf412fdcaedc19fca6ff9d0ca4432e0ca0a5fb5c982c378c973382cc95dafb3c905d567c8e428ffc8d8a2fcc8ac770cc89413d9c8371028c8204f4dc7f6e972c7eccc91c791691ac76a2f79c6d1da9fc6c8a49ac6c1625cc63a11c1c62e8af3c6290a09c6208537c5e40ca4c5d27ceac56d5a1fc543d1a9c51f3eaec51e9ac5c4c7f356c4bf7ec0c46f53dbc44599cdc441733ec39a003ec354266ec320f7ddc2fa7688c2cbe47bc2c3b91cc2c07ae9c252acbcc220121ac216282fc216191dc15d59d7c1557cc2c0ed1acdc0e307f2c0e1b54cc0ab8db8c010c585bff3a7e5bfeb2160bfe4da84bfbf85db
  | 6, 17 => 0xd814a70dd8098179d8055ab5d7d13fa4d7c729bfd7a6bacdd7a08a35d7942afed78115e9d75bfec9d7542f0ad73f63d9d7326a7cd6e5f731d6dd135cd5be79f3d50db8d7d4ed23afd463e80bd3cbb645d3abdebbd3811ad7d356bb94d32668a7d31d5c44d2d58148d2cfb92dd2aab521d2098596d1f0a4f2d1b116c0d190bb6cd185f0f4d156bfcdd149aeaad0c2a4cdd0bf5ec2d0a87f1fd098b3afd038e5cccff923f1cfa8b546cf8cf9a8cf7af00acf0226b6cef9657cceecd0deceb8b07bceb0e50bceac585dceabea3fce4dcbedce4c148bce4803d2ce46c5f2ce180770ce051115cdf26876cd9ab2e1cd6970b2cd465a36cd342c67cd0a2c07cc7481ec
  | 6, 18 => 0xe418dcaae406db61e3f4c537e3f048d3e3eeff18e369e45ce32707bae2e2b36ae2d48ce6e2a11c56e26cd6aee25dc2ede238ee61e2112a59e203e50de1f2b501e1c9c6f6e1be5abce186cacce0eae830e0aa56e1e04f10d0df1b8dabdf139509dee5f34bdebe81a7de7da53bde26f9f0de1d9f39de19b49bddd15fefddb8ceb9dd5826b9dd3e12b8dd3aca27dcdb3feadcd65ffedcaf7586dc8e329bdbe03e1bdbc73e0fdbb410f6db6374addada669eda8bdfaeda36cc4cda270f2ed9ed39ead9db68d5d9bb7b77d9b42f34d98186fad975dc3dd975ad84d9562ff2d94700ddd92ad937d8faa5b2d8eab2a1d8cbd31fd8c608b7d8b098a9d8536ba0d82e0c5f
  | 6, 19 => 0xf0a01b43f09d89fff07a807cf071b70af020ce2ef000c023efe6b45aefd95a13efd795b2efc76035efb05c7bef9ccd54ef8d1bfdef59bdf7ef1af435ef0cb01aeeec7cedee9fcee0ee438d4ced592043ed54e805ed4796a0ed16172eecf5bd57ecf44fc3ecbd7b82ec93a7c3ec220bedec1ea65aec16c0f4ec09244eebef5d24eb8a9380eb1517f9eabb4136ea7406aeea704a4cea3293aeea15e7a8e9b41182e9263a57e8f98cfde8d16ae8e8bd0804e8982e9be88e90bce86c9a68e8447054e82eb1d2e7b2acc4e7b08ef1e740dbbfe71c0733e6d772d3e65a3247e659d792e5ea4f96e58f2dd3e534b3c5e532ced6e51a4feae4ea0671e43552a9e41a4f2a
  | 6, 20 => 0xfe461d0efe35fddbfe0d7358fdf5e7b5fda2d08dfd6ebdc5fd10ef08fc6e2d39fc084311fbc8471dfb5167ebfb25ccfefb0707bffad89077fad499ddfac8fe66fa8eae6ffa7b69b1fa1139a2fa08a2d9f9be67b3f9a80a48f964e0d8f95958b3f95670f4f8e2b95af8e112f4f8c925a4f8a7c732f88de61ff885d502f82262e4f7f87894f7dda331f7ca140af78ba577f71d06d6f6f39cd5f68b08e9f67f5264f650db1cf5b516e0f59692bff54eb6f4f4c6adedf47034cff4417049f42eb5ddf4070372f374dadff334e7ebf32465b6f3242135f2f65ccff2ef04def2e6fb38f272227cf237a8edf1f93000f1eff7b3f1da5436f1d4526cf1a7f017f0f26d41
  | 6, 21 => 0xffe5ed26ff5c4f38ff4bd006ff4a4d8cff486c05ff20e38bfed4d303feb51ee1fe92a2defe52269a
  | 7, 0 => 0x3587aec6348c761632dabc31316976a1312b9b1430db267130ce91d3302f8ce22f41e4922e6961b52d532f8b2d2846762c46dc782b3f99ab2ac37c4c2a8e380129ce8d8627ff330124e27e4923f7e92423941d5b21de4b082194e8c92037d4601facb8561f7033c91e8492181af698e819fcdcbd19e066be19ba1ec417fa5bd415118c4414bc681a13a6f85712a2c9fe12550207117b9b0a112d08c50f7bb9480f49110e0f37dd2f0e7023560dbd2b1b0d8eb3d30d2f80320bde243f0b101f820ab4adc309e86dfb09c790d6094cab3006a6168f06779f470641460f062b20790612cec705427a1e053fdb7b0514ee4f049d523e0352024a02a51099008b727d
  | 7, 1 => 0x6c7b909a6ba2a17c6b6a5fa76b4aab856acb8a7f6a9a7a28697534116837ce9a67d2fe1a67cd6ed16779fa3d67243b1366e558d16631b1d6662cdfd15f8491825f507eba5e850c2e5cb65ad25ac8c95f5861135958329c11573077e95623313e55241fa454ce01505406ddd251ca40694f66dc0f4f36a8fa4b5bf3624ab32bdd4a4e5b5d4a08bc2349edb35d4970cc8e4942554647fb747d47e3055c476ff342462662154617139e45e89c5645dc8d81449ae759443616d94384b52f428384d8413b5f0540f974af407063f93fe1c5723d1f024d3c6da0a33c188d413c08d0233b28c1d23adc66a737bdd503365ed8e43654b14c3645a90035d42d9435ad773a
  | 7, 2 => 0x9d84e4199d0893a99c6e28a79b78b5e79b6bd24e994ca46b98fa57c198e7d3eb9655e423958f6af2935188d792ce85cf901184768f3ecf978f21860d8ed9ff178e289d6d8d7de1dc8bed52b38a6ce3c48a2428ec89bd03a7897f3b74887ea62e87659d58870a39e186e3004085925003840be468832394b5823c89e3816ad549804e88cc80245e7f7fe9b84c7f3856a27df175d97dd7502b7cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b34c34d7ad601e67ab527367a752b427946e4da79284dd67620d9db74b7e80b744376e473f775a6735d5bff71f6c46271c84d1a719924807167d63b6f4ee3266dfce96c6d13ab906ce534486ce0611a6ce020e0
  | 7, 3 => 0xd34df61bd2ad1fe8d2098596d134b39dd08351f3cfe76057cfd813ffcf99e309cf73437fcef53eedceafcca6cd9ab2e1cc6d2730cc0856b0cb17515ecaf0158ecaa52767c71db7fcc6197f3cc5acfdc7c532dce7c4d7d10ac1b7511fc095c867c066cd23bfbf85dbbec4a0cdbe9b5de4bdcaf761bdc0bc7ebd5bebfebd52b618ba9e9dc5b9f2cb64b98a0a69b817ab25b7e37ecfb7009315b656a56fb603d9b0b587319eb37fd439b3515cf1b120c0deb0165ac6afab1719aee8949fac515e29aba98c89ab028499a8d480a0a8d0f915a835d8cba8076183a7a8cba9a6c6be5fa6c673b7a50cf6aaa3f167cea3ae2370a37fac28a063b8f79e1212839da04c4f
  | 7, 4 => 0xfbf2f866fbc9b57dfae6c8c2fa8f7d6afa8c0fccf8333900f7dda331f7ce6880f7ccf55ef7c23afbf78ce987f75d2e2ff72122fdf71d06d6f5ac6498f5a92930efb05c7bedb8d4bbed387f54ed329c60ed1d4acbed0bdcb1ec42ee19eb9f369feb07a135eaf55d81ea5d9077e9fccae0e9f8bff7e9475e4de8d5bbe9e874b84be8457dafe7bb38bee62aa995e5543860e4de95fbe36264dde1e8a0f2e14790c3df139509deaec489deaa2c1dddfd62dfdd60eb97dd076d0fdcbcbfbbdc9e6a1edc175a6adbed0874dba82c2bdacc043bda8bdfaeda270f2ed99c8040d975ad84d8bda17ad88393c4d8310eedd814a70dd6ef288bd51358c8d3ae3228d3843bbc
  | 7, 5 => 0xffba396cff4a4d8cff34a24cfd31b98dfc4d7fea
  | 8, 0 => 0xe9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418e289d6d8151f4be7f3856a27bde9db26bca2ef067219c70578aea25499cf9b34384b52f3f42ac8c3c6da0a33c08d0233b576e79058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00cccc0000cccc88bb000088bbffff0000ff008b8b00008b8bffcc0000ffccfcfc0000fcfc8888000088ff
  | 0, 1 => 0xf0f00000f0ffaaaa0000aaffcccc0000cc005555000055550f0f00000f00003300000033888800008888030300000303
  | 0, 2 => 0xff333300003333ffcc0000ff00aaaa0000aaaaa8a80000a8ffff000000fffff0f00000f0f0cccc0000ccff
  | 0, 3 => 0xcccc00003333aaaa0000bbbb3333000033ffaaaa0000aa00ff00000000ff8888000088cccccc0000cc88555500005500
  | 0, 4 => 0xff000000ffff0000000000cfcf0000cfccffcc0000ccccccff0000cccc0033000000ff0f0f00000f0fffff0000fc00
  | 0, 5 => 0xf0f00000f00000ff00000000aaaa0000aaeeffff00000000cc330000cc3300ff000000f03333000033003030000030ff
  | 0, 6 => 0xcccc0000cc33f8f80000f8ff03030000fcfcf0f00000f0f3fcfc0000fcfffcfc0000030300000000ffff030300000300
  | 0, 7 => 0xff880000fffffcfc0000fcccaa880000aaffffcc000000000f0f00000f0c888800008800ff000000ff0ffcfc0000fc00
  | 0, 8 => 0xaa880000aa88ffff0000f0f0554400005544aaaa0000a800aaaa0000aaa0aabb0000aabbffcc0000fffffc030000fc03
  | 0, 9 => 0x444400004444ff000000fc00cccc0000ffffcccc0000ccc0ff000000f000f0f00000f0c0ffff00003300ffff0000fff0
  | 0, 10 => 0xcc000000ffff000000003333ff000000fe00000000000f0f00000000ff00cccc0000ccddbbbb0000bbbbf0f00000f0a0
  | 0, 11 => 0xf0f00000f0f5ff000000cc00cccc00000000aaa80000aaa8fffc0000ff00fc000000fc00330000003300ffff0000ffcc
  | 0, 12 => 0xaaab0000aaabcccc0000c0c0030300000f0fccc00000ccc0aabb0000aaffaaaa0000a8a80303000003ffa8a80000a8a8
  | 0, 13 => 0xfcfc0000fcf0ffff0000ccccbbaa0000bbaafcfc0000f0f0545400005454bbbb0000bb00ffff0000fcfcfcfc00000000
  | 0, 14 => 0xbbbb0000bbaa8888000088aa303000003000fffc0000fff0fc000000f000aaaa0000aa88303000003030fcf00000fcfc
  | 0, 15 => 0xcccd0000cccd00ff000000aaabab0000abab030300000333fffc0000fffcffcc0000cc00ffff0000ffaafff00000fff0
  | 1, 0 => 0xaaaa0000bbffaa8800008888fcfc0000fca8bbbb0000aaaaabaa0000abaaf0f00000fcfc333300003330444400005555
  | 1, 1 => 0xff000000ff0300000000ccffff330000ff00555500005454f0f000003000cccc0000ddddffff0000fffcffff0000cc00
  | 1, 2 => 0xff000000ff5500fc000000fc00000000000fffff0000aaaacc000000cc00aabb0000bbbbbbbb0000baba333000003330
  | 1, 3 => 0xff000000ff33bbba0000bbba55540000555403030000030ff0f00000f0fcff000000aa000000000003ffffff0000f000
  | 1, 4 => 0xccff0000ccffcccc0000cfcfcccc0000cccf554400004444f0fc0000f0fc88880000888000ff000000fc003300000000
  | 1, 5 => 0xffcc0000f0c0555500004444ccc80000ccc833330000333fffff00000303030300000000555500005544aaaa00008888
  | 1, 6 => 0xfcfc0000ffff00000000fcfcfcfc0000a8a888880000aaaacccf0000cccffcf00000fcf0f0300000f000ffff0000fca8
  | 1, 7 => 0x303f0f00000ffffcfcc0000cfcca8a80000a800445500004455000000000033000f0000000f555500005550
  | 1, 8 => 0xccff000000ffffff00003330ff000000ffcc88880000bbbbffff0000fcf0333300000000aaaa0000aaa8f0fc0000f0f0
  | 1, 9 => 0xf0f00000f0e0ff030000ff0303000000030000ff000000ccaaaa0000ababaaaa0000aabbfc000000ffff0f0f00000303
  | 1, 10 => 0xffcc0000ffc000ff000003fffcf000000000fffc0000000033000000ffff0000000033ff000300000003ffff0000fe00
  | 1, 11 => 0xa8a80000aaaacccc0000ccc80f0300000f0300000000cccca8a80000a8880000000000ccabab0000aaaaffff00000300
  | 1, 12 => 0x88880000aa8833320000333203030000ffffffcc0000aa88fff000000000cfcf0000ccccfcfc0000fcec0f0f00000f0a
  | 1, 13 => 0xaaaa0000aaafc0c00000cccc030f0000030f003300003333fcfc0000f00000cc00000000333300003030333300003322
  | 1, 14 => 0xffff000000ccaaaa0000fffffefe0000aaaaffee0000ffeeffff0000eeeefefe0000fefefff00000f0f0ffaa0000ffaa
  | 1, 15 => 0xfffa0000fffaffaa0000aaaafefe00000000ffff0000fafa00000000fff0ffaa00000000eeee0000eeeeaaaa0000ffaa
  | 2, 0 => 0xf0f00000f3f3fe000000fe0000cc000000cc000000005555fafa0000fafa000f00000f0fcc000000ccccfff00000ccc0
  | 2, 1 => 0x10100000101aaaf0000aaafaaff0000aaaaf0ff0000f0f0f0f30000f0f3cc000000ff00fffc0000cccc00000000ffcc
  | 2, 2 => 0xf3f30000f0f0fffc0000fcfcffee0000ccccfffc0000f0f0ffff0000ffee000000000055feaa0000feaaffff0000000f
  | 2, 3 => 0xf3f00000f3f000000000111100000000ffaacccc0000ffcc005500000055fffe0000fffeffff0000fefe000000000505
  | 2, 4 => 0xffff00000033000500000005ffee0000aaaafffa0000f0f0fca80000fca8f0000000ff00ffee0000eeeefffa0000aaaa
  | 2, 5 => 0xfff00000aaa0001100000011aaaa0000afaff0f00000f5f5f0f00000fff0fffa0000fafaaa000000ff00ffff0000fffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x400814c080201980802003
  | 4, 0, 0 => 0x201c0c0340383c0c1a40383c321440383c0c1840100412174090440c0040103c1a1440383c1c1640a83c1a144038440c13409044200e40103c0c0e403834180b402004120a40200812084038040c004
  | 4, 0, 1 => 0x13044200e4038941a14403834280b402090020940888c28224038401c2140d8441a14403844200040d818282141000802094038443e1e40383c281d4038181c0b40383c1a1c40d8440c0e40d84420144
  | 4, 0, 2 => 0xd83c0c14417834282e4160080e03403844202d4160ac2821408834282a4038441c294020440c05408818002740381828284130440c0040a8442014403834120b4088401c274038441a0040381800214
  | 4, 0, 3 => 0x38182835403864280b4078181c274038d01a14403818300b4038cc0c0e401034280b40d8440c0c40383c1a0e40a834280b40383c0c004038c80c144088ac28314038040c13403834283040383c200e4
  | 4, 0, 4 => 0x90bc0c0e403844302940887c2827416008700941c8441a1441c018282e4038502c2840383c0c2d40387c28214038503a0b4078342827403834380b4038cc1a144038446e144038d80c0040a83c0c144
  | 4, 0, 5 => 0x38bc0c0040381806314038440c3d4020f002094038bc200e40d8bc0c1440d8440c0940383c1a0c4038440c004090bc1a144038e02829403834283b403844200e41601c020540383c1a3a40200870094
  | 4, 0, 6 => 0x38440016420844200e4161000c14403844201840d8440c1c4010440c0040383c1a1440d844281640685016274090e00c14401044200e40383c0c0e40a818280b41f8440c004020087c0941601806274
  | 4, 0, 7 => 0x38cc200e403834740b403804200e4038e0201440d8040c14416044564240383c1a09403844201a4010440c3d4
  | 5, 0, 0 => 0x161280c1413a8442014138c545807088382ca490381828215020040c0c13a9202a1106851408020311c42a46038441a0951601c0c4510a810041103039408020884028a20038040c44503834282118a8104c2f0302540e060685016a070881886175
  | 5, 0, 1 => 0x201ca00d0a28b00e141488540e110310862a12038440c4f5020540c1410a8105e060489d4580d0a0844ea0707818281750213802060a28b00e0f03025458070093412a04090040c14503844981418a81096110a059422060709c62a120305042275
  | 5, 0, 2 => 0x3818ae1410a8b00e1103061458070884038a2c038183c215020981a1410a8b0224c0a09d40e1106850aca02088181c1750104420140ba81ca0060a0c5458550081828a150881828545090440c0929a8100e1129051422510b09c62a04131280c145
  | 5, 0, 3 => 0x2c178225d0a28100e01031714585b2d01828a07089442c2e50901c0c1404281c2206228c545850030504ea0403050b221502098224c0a281094060a09d40807088382ca58039281a14516138020604a8b022062109d42401030502ea48010441a145
  | 5, 0, 4 => 0x2044981413a8b02a2f068514220d0a09c62a2c0397c0c14502098a0060a28100e0627885402140b09c62a2c0383428085020f0220623a91822060a089408070a0a442a0406850422750901c22140b29200e110306142a11068502ea040383c0c095
  | 5, 0, 5 => 0x1601c220602a8480e110307140e110307862a04038f80c0c50101828210ba8100e113202540e11030302ea0707818121751601c220631a81c2206310c540e11070582ea2c03818286150201c22100e28104c010318145811031144ea070885052315
  | 5, 0, 6 => 0x901c220628a8100e0133051408070685010a04258040c145020040c6013a81c1e1103039458110a0a44ea2c038040c0e52401c22190a281082110805140e010a0585ca2c0380420145010441a140ba8b00e380305140e060a19462a042801828275
  | 5, 0, 7 => 0x3844281618a8b00c143289d4d268030504ea0413044282952401c70060a28102a2f0685148c073401818a2c088183c27503818280818a81c22060c05d4580708818cea2c03818180b5160085e0d0a28100e5f0305140e11080702ea000200802094
  | 5, 0, 8 => 0x201c70060a28b00c140409d458073685842a1203844121652084420140ba8100406048854d2070883428a2c038bc0c185161b00c1413a81c2206358c5458071984028a48038441a1c50201c22060d28b00e113505940826088189ea040381828615
  | 5, 0, 9 => 0x38440c1c18a9200e110a0754b0070881830a001601c0c034160440c6b13a8502c71138c5424073801828a04088189e2752401cde0d0a28b022140b09d4dc07088181ca0408850522750201c020607281c28161085d40c091089c62a040380420145
  | 5, 0, 10 => 0x1601c5e190a28100e330805140e0f0883428a0403844d4165161d0e6060a28809c010305140e11031c82ea0403818a22150201c0c0c05a81c22060d05d47811030502ea041301828085020085e0d0a281c22190a05d45807068e842a12038040c145
  | 5, 0, 11 => 0x2018280813a81c220d0e05d4580708840eca0403844984350201c22140ea81cde060a0c540e01030382ea0703070421750380420140ba8b00e14149d5408071781830a043601828275038e00c140ba81c0c09108b9458071c01812a460a8441a145
  | 5, 0, 12 => 0x161bc0c1413a8100e0d1d0854087a0883428a041e0440c0951601c5e0d0e289822140b05d40e113685862a0708818c017503818120818a9e40e060a02d458782d0502ca48038041a1451601c22063ba81c5e060605d408070485842a070a058e22e5
  | 5, 0, 13 => 0x201c5e190a28b00c090409d40e2f0a05862a2c27044cc14502098220628a9600e3803051424070303042a070883474315039c00c1418a91804110685140e110a0742ea04038041a1450201c0c143e28b0f65a0303140e6f068502ea071984028175
  | 5, 0, 14 => 0x130440c1c0ba8100e11031dd48c070881830a0408818287e51601c5e140ea8b00e063e821458070683042a040384420765088502c270ba8100e2f031c948c0734018c0a04038505275502098de060a281c02060a0c54083c1781828a04038e00c095
  | 5, 0, 15 => 0x1601c0c830428480e820305145801030504ea0408818182e50201c5e0d0e281004110310d4240703050e2a0408818a22751601c221440a8b05e140b09d40826088242ca2c0883474275038440c8018a8441816138b945807089fc28a12038040c095
  | 5, 1, 0 => 0x161785e060a28b00e850305140e11081d82ea11030704e175020985e140b28100e4a03031408110303014a04130441a3a502090220d0a281c5e060e0c54080708a102ca040888c0c145020900c1410a81c020d0a05d4086f030504ea5e0881828175
  | 5, 1, 1 => 0x209022064328100e110a2054082f0a0584ea070883418315020441a3a13a83c0c14138c545807078502ca2c17818382751613802063128100e2f0a07548c070886428a040103c0c1450201c0c7d0428100e0d0608540811048584ea122d0440c145
  | 5, 1, 2 => 0x1601c028a0a2810bc2f03051408074281828a46038441a1c5130040c140ba84822060609d408070890c2ca20038e00c14509044281629a8104c2f0307148c071c01828a04090440c0e54481c220d0a281024110805151007088190ea0403844980c5
  | 5, 1, 3 => 0x38440c470ba8105e060e09d458070781838a2c038440c8c51613802140b28b00e11060a5510070893428a0003834280b41601cc8140428100411320514dc071783428a2c3d9680c605160441a0c13a8b00e8b0a05940e820305062a020781828175
  | 5, 1, 4 => 0x1600822060c28b00e01031f54d2073401818a0703174280b51623422142ca9180e110a075458072806428a04039280c72516008025a04a8104c110683142411030382ea040383c281650904420140ba8040c141385d48c073783428a041301818215
  | 5, 1, 5 => 0x383c28160ba8100e0f03071458070882520a0403844182951623c22060a281024060a08540811068304ea2c038040c835020980c1438a9240e140b08540806060844ea07088502c8e502098020604a8b02a110318d402060609c5ca2c4101828275
  | 5, 1, 6 => 0x1601c22064928b00e1108039408071f01828a04038bc0c4750200822060c28100e01031f54581b0881828a0403050e22750201ca0190a293822060a0c54585e2501828a2c038440c9151001c020d0a281002060489d48c070083428a04090441a145
  | 5, 1, 7 => 0x2008281610a81c220d0a255528070884028a040381818085020502c5910a8b126141082942411068502ea04038040c4350383c0c1c0ba8b00438030514240103050a6a2c089082c2753c81c221414a8480c141085d40411030302ea2c0384430165
  | 5, 1, 8 => 0x200870060a29a40e680318140e010305132a98039b00c1450201c22180b28100e11080394081b0881828a071f01828175038440c5c18a8b0961106851428161089c62a2c038940c1450225c22060a28800e6803051402060a0b92ca2c03818280b5
  | 5, 1, 9 => 0x20085e060628b00e1c0b08540e140b0845ca2c03840282150201d36060a281c224d06851458071c0502ca2c038440c00502008021104a8480e1103039402063009c5ca120384420145038443c1618aa6822060a05d408020307042a07088302c175
  | 5, 1, 10 => 0x8818c02718a81c2816040c540e11080382ea0403804c81450901c22510b28100e3e030254084b0883428a0708818121750201c4a060a28452614050c545807178302ca1b08818281751601c220d0728b00e1103275408070305138a2c038181c215
  | 5, 1, 11 => 0x201c201410a8b00e113b8a5408071c0502ca2c0a05810275088189e27172810220623829408070881800a2c038440c9e51601c220601a9180e680302540e060a02c2ea2c038040c1851601c0c0905a81d36060a05d458071c01838a041e04428165
  | 5, 1, 12 => 0x20f022060e281c2206070c5424070305042a12038042816503844381618a81c22100a0c5408070318010a044d0bc0c1450201c5e0c0b28100e1106839408070893144a2c0881828a150201c0c0e10a8440c1411281408070e05842a044f8440c145
  | 5, 1, 13 => 0x16044381613a8b022100a09d408070081830a0703038421750201c0c0905a81c20141085d408071c01838a060a0204e2e5038440c000ba8b00e1103291546060a09c62a6c030504e2e50901c220d0a281c0c47108c5408072885842a69038e00c145
  | 5, 1, 14 => 0x209822100a28b00e1103109510070305042a04120440c0c50384420060728b022a70a08940e01030302ea2c03844ee1651601c02a60a28100e113b8a54580708a9428a2c0311c42275038441a0e0ba81c0206310c545811030384ea6e038440c185
  | 5, 1, 15 => 0x2044201413a810240f030514083c0081828a11030505c175038441a142a28104c1128859458070881952a2c038040c6750217822140b28b002063109d40e11032a02ea0717818121750201c94060a281022060a02940826088181ca041304438165
  | 5, 2, 0 => 0x39280c140baaac0e060a2a9422060a0282ea26088181c1750901c0c0910a8440c51138b944c11080502ea0403844ee1653481c020d0a29202a11030514080708a9428a0700818d63151601cfa1604281022060709d4587b2d01812a04088702c275
  | 5, 2, 1 => 0x20440c141528b00e110a0a540e010307062a040a8440c145160040c6b13a8b00e060a0c140e0d0a0842ea2c03834122152481d16140b28440c47138c5424070a058e2a04089442c2750201c22062129b80e380305140e110803828a040384428ac5
  | 5, 2, 2 => 0x1601c22060f280822062385d408071781950a2c038195c2150384498140ba81c22100685140811030245ca0413004281652312c220d0a281c22ad0a0c5422060709c2ea04038440ca950884028270ba81c2206430c54240f030502ea11048584e2e5
  | 5, 2, 3 => 0x2c01c1a1410a81d64060a0c545811568504ea072801828175020bc0c141728080e01048c545801030704ea2c03ac428165038302c2118aac00e0103051408af0881828a04039280c095020440c090528100e11031154d2073401828a480883428275
  | 5, 2, 4 => 0x130441a140ba8b018161089d408120881818a2c03845660950201c221414aa200e2f0685144c060a0842ea04130040c1c50201c0c141828b00e060a0214082f0305014a0700818c01750201c1a0910a8b0780700825408010a0584ea150881828175
  | 5, 2, 5 => 0x4481c70060a28b00e0f0303942411030244ea04038440c1e51601c1e100a28b00c14108894085e0081828a20038040c0c53701c5e5d0a29180eb503051408070893012a2c0381908215160545e060a281c0cb4108c545802008244ea070883412315
  | 5, 2, 6 => 0x20087c060a296078114985140802178188ea020881828175161680c145ca8b0220d0489d4b0150881828a2c038440cb850305042270ba81002060e09d40e11032b862a0717834283150881828590ba8b04c2f0685140eb7030516ca040381828655
  | 5, 2, 7 => 0x3844ba1e2b29604c1106851408260302442a040381828085038440c4f0ba8100e11030b540c0c1089c5ca2c038f828165090440c0c0ba81c220d0a2e940e110a0a42ea940383c0c1451601c027d0b28b00e11048a5408073601828a11068504e175
  | 5, 2, 8 => 0x20985e0d0a2848025a030514220c0b09c62a040383c0c0e50201c1e100a28040c09138b94080708818d6a69039a00c0951601c5e1414a8104c140b1c5408151781828a782d01828315160440cae13a8b05e0d0a09d408260883412a040384428165
  | 5, 2, 9 => 0x201c220914a81028163889d40e060a0202ea120383c0c145038440c2d0ba810220d0489d458071c01978a1103050443152c0441a1413a8100e11032e14580708aec2ca2c038452216502018122113a81cd8060a05d40c143889c5ca040883428225
  | 5, 2, 10 => 0x383c20140ba8480c141094d40ebe030516ca0708818fa315020bc1a1413aa240e0106851458071a01828a2c03af428085160440c8413a8440cb4138c5458070783428a0417818285950201c7c140b281c22140b05d458070085120a48038441a435
  | 5, 2, 11 => 0x38440c4318a9180e680a05940411030242ea460a8440c1451601c281605a81134110a059408073781828a04038441a4350201c5e0627a8bc0c14138c5408020305016a07078181c17503819502118a8100e2f0a0a540e11060585ca2c03844200c5
  | 5, 2, 12 => 0x21e822060a28100e0f06851458071981828a2c0a83428215010bc0c140ba8b00ca81089d458070881900a073401828bf50201c0c090428100e38032f1408071f01838a6e03928ba145160440c7d13a9200e11068e9458070081918a20038040c605
  | 5, 2, 13 => 0x384412160ba8b11e0103051424070881818a04038502c0b51601c5e0628a918220d0a09d408070081828a0408818840a51601c0c1c05a8100e110803140e0f0305062ac0030504e2e5039bc0c140ba90422060a05d408071a01828a0708818a2175
  | 5, 2, 14 => 0x38bc28160ba9240e110a30945807178242ca0708834741750201c66060a281c22100605d4f2070884028a4e0081828315020541a1410a8100e0103305408021781812a2c01034282150383c1a140ba8b01e060a09d4584e3401828a01030304e315
  | 5, 2, 15 => 0x1601c221f0a28118a1103051458070883430a2c038bc1a3a51601c22066228b00e114f059490070883418a2c03818302150201c0c1c05a854220d0a0c5586070883428a041303c0c145038040c140ba8b00e0601821422065409c62a150305042315
  | 5, 3, 0 => 0x38bc0c1c0ba810040d0a08540e33030502ea0407818282750901c281610a9b8ba141089d45807250502ca044d0040c1451001c22140b2810044a030514587b2d0502ca2c038057a1451601c220643a8100e2f03145440070305010a0700818182e5
  | 5, 3, 1 => 0x381828c818a8b00e190a08558a11030502ea0408851845951631c0c1410a808220d0a0c54d2075a81828a0003844200e4120440c140ba81c1e060705140807178242cac6038440c1451303c0c140ba80036110305100e010317062a070093412315
  | 5, 3, 2 => 0x781828270ba8b00e110332d492070885052a04010440c425160040c5c13a81c0c0c1085d408110a0585ca04038441a1850201c5e0d1d28100e8203051458070881994a6e03844ba1e50380592060a28100e060c08540e062788462a040104498145
  | 5, 3, 3 => 0x901c220630281c02060485d45807280502ca2c0313c422751601c1a1c10a81c2264048c5458071c03428a2c038040c9d50201c94140b281022140b029408022801828a07078181a1451601c22420b281c220d0605d408110305198a070881830315
  | 5, 3, 4 => 0x16044c80913a8100e1103329408076781828a0403818e4215163380c1466a8100411031154083c0305042a04038642821503804cc1418a81022060e0b945811030604ea0703050e217500818c02718a81c22063b05d408240881812a2c038bc1a0c5
  | 5, 3, 5 => 0x20e422060a29a40e68031894585a03051a2a04130440c1851601c020601a81c22190a0c5408072501838a2c038503a215020440c1c0528000e1103001022c70305062a11288584e2e5020905e060a281d7c11068515a0070081828a041e0441a145
  | 5, 3, 6 => 0x1609870060a28800e010305140807280502ca0700818c02e50201c1a1c10a81004110a0a5408071c03428a2c009982827503844281669a89822060605d458010305142a46038441a3a5038440c8769281c2206390c5408110a0a4b2a12088502c275
  | 5, 3, 7 => 0x6181daa060a28b00e060a0ed40e1126851a4a0403844981c5038bc0c0c18a8104c140b08540e110817428a040881830275088189e2718a81c220d0e0c5458110c8504ea2c03818c40850201c5e0d06281c0c1c108c5458d42d01828a071c01828315
  | 5, 3, 8 => 0x235c22060a28b0220d0e09d40801030505ca07378342831516018382113a8042816138b942411030502ea04038503a215160e00c1413a8104c110c851458111585014a69039a02816503818a22118a8440c0c1385d45807088782ca2c0081828d65
  | 5, 3, 9 => 0x88502c2718a81002060a02940e090b08462a2c0314442275020980c1c10a8182808138c5458070081884a04130e00c145038440c4f17281c22140e8c5458070887052a040a0584227536018282718a8b05e060609d408020305010a04039bc98145
  | 5, 3, 10 => 0x1601c02b30a2810241103025422140b1642ea2c088503a2753701c1a1410a9180e1106831408070305076a042f01828215020b0040104a8b0de0d0a09d458070894452a04130bc0c0c51601d081610a81022190a09d45807031ac10a04130441a1c5
  | 5, 3, 11 => 0x20bc0c0c13a8b00e066c82140811068704ea2c038183808503818280817280822140b05d408070093028a2c0383c0c0c51001c020604a8104c6f0685140e010685062ad8038182808503a8c0c1418a8100c1c1089d40838030504ea2c0485842275
  | 5, 3, 12 => 0x21bc1a1413a8100e11288a540e1108051b4a2c00834282750888cba1413a84822060614d408070a05810a04090bc0c145090040c1413a8440c1c138c545807088181ca2c03844201450209822140ea8480e110311d408070887052a2c08818c6225
  | 5, 3, 13 => 0x1601c02090528502c71138b94002c088ac28804038f80cdb5162bc22930a281c22840b0c540411030702ea07340182854502044281d13a8b09c010303149007088181ca06048844e2e5090440c090ba8440c51138c5458020382410a2c0380428295
  | 5, 3, 14 => 0x16045081613a8100e062388540e063e82062a2c03051ba275020bc28162ca8100e1103039408070884028a11048584e3150393428216e292c22060a05d4242f030502ea0403818380850201c1e060628b00e010307945802088ac28a04130041a145
  | 5, 3, 15 => 0x384438160ba81c22100a05d40e11048585ca2c038442009516018fa0813a81c1e060605d4080700818c4a790383c0c145038040cdf18a8040c14138c5408070085052a6e08834282750201c22de0a2810020d0a09d40802178502ca0708818a22e5
  | 5, 4, 0 => 0x1601c5e510b28100ee103051458071f03428a2c3d9680c5c51601c282938a8b00e010336540e11288582ea2c038bc0c0e51601c5e1c0b28b00e2f080515b0070081828a020081828175020085e060e28b00e060a3814580708a002ca07088181c175
  | 5, 4, 1 => 0x239022060a29b89c112e8514580708818d4a2c719680c14503030422718a8449a1413b71408070884012a9403818280b52c01c22060728000e0f030390080700818d6a120384418165020080c0c10a8100e110685140e110f850aca2c03b8828085
  | 5, 4, 2 => 0x38441a140ba81048110a0594080708ab428a0403850527150381828210ba81c02140b05d402060489c62a04038bc0c0e51601c0c6d10a8100e2f0e059408071784028a072e850425650901c220604a8100e060a3814584e00818c0a690381828e55
  | 5, 4, 3 => 0x20080e0104a81134060a085408070605842a070305042d25038f80c1418a81c2206738c540807179442ca0703030422e51601c700606281c22100485d504060a09c62a12038bc0c145038040c7d18a8182871138c5408071f03428a2c0384428e65
  | 5, 4, 4 => 0x38182871172810481103071408d70893028a041e0440c0c5160f80c1413ab180e110a05945801031f44ea070081838175038040c0917281c5e060705d458070685016a07030301031502268220d0a281c5e100a05d4080708818d4a48038441a095
  | 5, 4, 5 => 0x1000802060a28b09c060a02140e0f0317428a2c03844a2e951601c22147428104c3e03051408071c01818a2c0303010275038440c6d18a9180e11030394581508a9c28a2c08a4c840a54401c5e060a28b0961126051400070783428869271a00c145
  | 5, 4, 6 => 0x888c28277528480e11032a140e140b1c42ea070883412175020f80c1413a81c0c14058c540826088302ca0703024421750897428272b28b00e0171051408070685016a0717818283150201c1a144e28b09c110a059424070081818a04038440cae5
  | 5, 4, 7 => 0x231a00c1413a8b00e062e0214580700851d2a04038440c8450200822062e28b00c140589d4081103051d8a04088302c2750209002060a28b0044a498514080708851d0a0717834281751601c5e0d04a81c02640a0c5458077581828a2c038440c7d5
  | 5, 4, 8 => 0x201c0ca810a8b00e0f03051408077581828a04038440c7d503818c00818a89822060485d458072503428a2c08834280a503805dc1418a8104c060a02d44007008502ca0703051da31516004c81413a81022060a089458071c018c0a040904428165
  | 5, 4, 9 => 0x3701c221f0a28b0041103039408060a0845ca070781828da5038bc0c0918a8000e110f851008060a02c4ea2617818281750a058422717284822140b05d408120881838a2c01045264250201c5e0d04a81ca216108c54b0071783428a2c038440cef5
  | 5, 4, 10 => 0x201c940d0a2810220d0a0294f65a0305062a2c1201c020954401c1a1410a8092614108c5408060a08414a2c288584227508818282e4b28b00e660a021458070310842a04038e00c605020441a141728b00e010332d422060489c2ea2c0318010275
  | 5, 4, 11 => 0x4038440cef502178225d0a28100e0f0305142411030702ea0725018283151601c22520a28b00e5006851408260081818a2c0a818282151781828270baa500e110a0a54240700818c0a2c1781812275
  | 6, 0, 0 => 0x1601c0c0c1089d80878038442816603818ba14108c59e20708818283161601c4c0103025808f0038441a1461638c0e0103051808f003818282161601c0c1404335858a308818282763c8100e110a0598580717818281765f0440c14138c5858075f044281661601c4c060608588c3c038440c146
  | 6, 0, 1 => 0xb00e0627885458070305042dc6000102a1106851408940381828216161e00e11031458d207009a00c146160480e060a085824070881828dc6020b00e0103031808070881812176010440c141894d858075b8040c1462c01c22060a05d8580713018287160001c1e060a05d4b02c038440c096
  | 6, 0, 2 => 0x161a022060a09d8002c038440c1850396822060a0c585807089442c316160449a060a09d8000700818c0315020b00e11032a1858062e850422760201c5e060a05d80e110a05984316020b00e2f030258001508818283151601c02060489d8b02c038bc0c1464a01c22060a15180894038441a146
  | 6, 0, 3 => 0x1601c0211031ad808f3038440c146160440c1413b318f22c038040c1461601c02063e85180211030504e316021e00e110307180807790440c146161e00e110485980e260881818316160442816138b98d294038040c146348b00e11031818580700818280861601c0c143889d80802008440c146
  | 6, 0, 4 => 0x162340e110a05980004010441a1451600822930a0c58086e038440c0c6020b00e4a030518082c08818280a61601c28162c88580802038440c0c6000b002063009d5102c0381828216000480e110a0594006e08974282751604428166109d800040101828215160442816138298b004038440c096
  | 6, 0, 5 => 0x7b8b022060a09d80e0108818282e6022504c110305185897038440c146020b00e0d0a0858b004038bc0c146038040cf60a0c58dc2c038502c2161601dea110305188c2c0384418166038440c0c138c585802038502c216240b00e1126051808f4010440c146000182821138c540e110a05862536
  | 6, 0, 6 => 0x20b00e1126051822062e8504e316163e80e110a0598000708818181750201c02110a05988c0708818281761601c220d0a0c58240708be40c146038449a06048c58580700af80c146161ec0e110318180e11033e0283160201c02060a02185807008502c316000100e110306140007088189e315
  | 6, 0, 7 => 0x22200e110685180004038502c2152c0b00e11032a1800073601828315160080e01088258002c088189e275160440c1413b718089408818282761604822060a09d8dc07009a00c1461601c02060a3358000703050422e5000b00e38030514082c010440c4763c9b80e11030518f204038040c146
  | 6, 0, 8 => 0x100e110c85140007088502c3151601c22060a159858070881828fb6020b00e01031818086e03844ba1460384428162c8c58580708a102cc26000b00e06288854580700818120864401c22060a0c5800070305010315020b02a1103051890040384498146020b00e500305180878038040c146
  | 6, 0, 9 => 0x2c0b00e4a030518d22c039a00c146160f00e110a0598dc072f044ba1460201c220d0a0c580846038440c096000b0d8060a09d4082c130441a146000100e11031c94dc07088502c316020087811030518080703050423160101c22140b0c58082c13018282160201c021103071800041e0440c145
  | 6, 0, 10 => 0x20b00c141089d85802088502c276000100e1106871458075901828316000b022140b09d458070081828e563481c02060a0c580e110319828316000100e060e08545878038040c096000100e38030514002c038242c215160040c14138b98002c03050102757e0b00e110a059808077c81828216
  | 6, 0, 11 => 0x160440c1413a59858070881818b96020b00e110a0a580004038440c6051601c0c09108c585811030504e5461601dfa01030518082c0883428276000480e0103051400070881838315020b00411030518589f038440c1460901c2206048c58dc2c088502c2761601c22062382980004038bc0c0c5
  | 6, 0, 12 => 0x100e110a075458ff038455a146240100411030518000708818a23150392c22060a0c580004039bc1a145348b002060a09d858110319828276163f80e060a085858070a058e2316230b00e01030318082c038440c4f60201c22060a15985811030504e316000104c110a05940e010305062536
  | 6, 0, 13 => 0x201c22067b051824070881a021460209822f9030518b06e03844ba146020b00e6c030518580703034282160001022140b09d4580208818281763d81c02060a0c5858fa038040c146370440c14138b98902c0384428166164000e11030518f0070881818316000b022060e09d4b004039280c146
  | 6, 0, 14 => 0x161ec0e110311d82407818440c146020440c14138c58082c0384428166160900e11030318002c0384508165161e022060609d822060a0584e2e603af82206060c58082c03818280861601c22060a40980007088242c315000b022062889d40004130440c1c51601c2206049599fe070881828316
  | 6, 0, 15 => 0x3701c02060a0c5858ce038440c1467f01c22060a0c58000408818382750101c02060a0c58002c088242c2751601cbc110a059858ff08818282760001c02060a0c5408117c81828276240b00e1103071808070881829046021b8bc11030518587b0081828276000100e01068514580708818280a6
  | 6, 1, 0 => 0xb002060a09d4580708acc0c1460881828271885d858060a0844f056230b00e1126051858f1038440c0c61601c22140b05d85811030244e3167e0b00e01030518080703034282160200822060a05d8583c038040c146020b00411030258002c03818fa0851601c4c1128859890040384428166
  | 6, 1, 1 => 0x38440d010a0c580011030244e2e51601e0c0103051808070881828c260201c22060a02988c9408818282761601c22510b09d85807340440c0c60201c2206260518dc2c0081828276020b0042f03051858075901828ed61600802060a09d858027801828216038440c0d0a0c585807089340c0c6
  | 6, 1, 2 => 0x2c010041103051858071300428166160440c0d0a09d88c2c038040c606021a40e110305188c6e03844ba1461601c22060a0a980807818441a146230b02a11030518082c039bc0c1461601c1e110305180004130040c145240100e1103071858070881884146038042206060c58082c038440c516
  | 6, 1, 3 => 0x20080e110311d8000400818282751601c22060482980807088502c176000100e110311d458010881818276020b00e11048598902c038040c1462c0b00e110a0598dc3c038440c1460001c0c0c108c5400070893428dc51601c22060a0a58580708818381761601c2206048b98585b038040c146
  | 6, 1, 4 => 0x13c022060a0c58082c038040c146000b00c0c1089d4d22c038440c096020b00e2f0a05985807088502c906088182827828c585807008502c276163c00e140b0858082c038441a3a60001c0206048c54584e008440c1461601c22065415980e1111818282e602098220606851858af038440c146
  | 6, 1, 5 => 0xb002060489d458072f0040c1460201c22060a0a5808070881838176230b00e110313d80826818440c146020440c0d0a09d8b02c038440c1c6021ec0e110305185812038440c0c61601c02060a2d980815038440c1460001d04060a0c54580708819ed0460201c1e11030518000703050e2315
  | 6, 1, 6 => 0x2301c22067b0518587b038440c096020b048110305188c2c039b00c1460240c22060a09d80e0f08818281761601de4060a02185807838440c1461601c02060a05d8082c038bc0c1c61601c22060f0518002c038040c7d5000b00c143889d49004038040c1462c0100e110a0599282c038502c216
  | 6, 1, 7 => 0x20b00e060608580011030304e3152c0100e110307185807130502c716230440c14138c585909038440c146038449a140b0c59e007088502c3161601cd01103181858070881829086000b00e060602148c2c0381828086000100411030314086e038440c1461601c4c060488580846010440c146
  | 6, 1, 8 => 0x163c022140b09d80004038f80c1453701c225d0a1598b02c038040c1460001c22060a05d4580703024422760001c225d0a15940e1103428283161601cd8730305198688038440c1461601c2206061518082c038441a0c61601c22060a2fd88c070881829046161e00e112885980e0108818c0316
  | 6, 1, 9 => 0x1c22060a3494f22c03818282160001c2206060b948c0708818282e6020b00e060a1c58580108818c02761601c02140b021928075f0440c1461601c28163889d8dc0708818281760201c02060a05d804070881828176448b00e110305192807088502c316020b00e01030258d22c038040c0c6
  | 6, 1, 10 => 0x161e00e010a05988c2c038440c5161601e16110305180e2608818123164a0b022140b09d8f012038440c146001180e68030514002c03818280b5000100e11060594f22c038441a146021180e110a0598dc2c038bc0c146618b00eb20305180e11030502c176160080e2f030518d22c038440ca86
  | 6, 1, 11 => 0x3af822060a371858070a05842316021b80e110302591204038440c1461638c22060a09d8587b038040c0c61601c70110305180802038440c0962c0100e010305182407088502c3160201c2206060c58082c130440c0c6161e00e110685180e067b050423161601c5e060a059858074d04428166
  | 6, 1, 12 => 0x3c8100e11068518086e038bc0c146248b00e110a0598082c0881818276038440c14040c580802038bc0c1464a0440c14138b98002c0381828ed53c8100e060a08585807088183c566160440d0d0a09d80846038440c1c6039b022060a0c58590c0881828276230b00e110485980e11030244e316
  | 6, 1, 13 => 0x21e00e110685185874038440c1460201c5e060a0598586c0881828276230540e110305180e013401828316100b00e0103051800070881812175000b00e063002140e0126818283167801c02060a0c58580708818840a63c81c22060a0c585878038455a1461601c2206870518000403818280b5
  | 6, 1, 14 => 0x901c0211030518d26e03844ba14616004d0060a09d82411030504e2e603804b4060a0c59280700818283161601c2206300c5858f000818282763c8b022060a09d8000717818281751601cd05a03051808071c0440c146160440c140409d8dc9403818282161601c22140b1598002c039442c215
  | 6, 1, 15 => 0x21180e010305180807378441a1461601c22f60a0598580708818289563c8104c11030518082c088502c5960201c22060a2e58002c3d9680c145038440c640a0c58580708818290f6000b004930a08540807790040c146038449a930a0c5858060a0844e2e61604822060a05d8d22c038040c606
  | 6, 2, 0 => 0x100e2f030254002c03834282151601dea0103051858be08818282761601d340103051a202c038440c146160442816138c580e060a084625361601c22060a3a58dc2c039280c146160080e4a030519282c0081828276000480e060a0854082c0104428166000100e0103031422067b0504e316
  | 6, 2, 1 => 0x204822060a05d8587b038040c6061601c220604ae580e11033b828316000442816138b94902c258440c146021b80e11032a18f20408818282760901c02060a0c580007089442c3151601c22140b411858f40381828216160440c640a09d9562c038440c146000100e11032a145807888040c146
  | 6, 2, 2 => 0x1022060a029422060a09c5c316000b022510b09d4002c038440c4251601c22140b0b9800880381828215898b00e110305180807008441a1460201c22060a2558082c010440c1c6163e80e060a0858d22c038440c6261601c22146116588c2c038040c0960001022060a0b9458070881829126
  | 6, 2, 3 => 0x16008781149851800040383428215164580e110305185807088502c0a608be40c14138b98580708818fa086164540e1103051858070881828cc63725022060a09d8080208818280a6164500e1103051858070305010aa6160080e11031098000208a4c283153c01c2206048c580004039280c145
  | 6, 2, 4 => 0x7a01c22060a0c58000403844981450201c22060a4498000708834283153701c0c14108c58d22c0384428166160900e110302588c070881818316161e022060489d8040703050423160001c02140b0c540ebe08818123161601c02060a1598d22c0381828086163380e060a021858078b8440c146
  | 6, 2, 5 => 0x20980211030518082c038440c0e6038182816108c58082c0384438166020b00e110805180e110317428546898100e11030518001208818282750201cd0110305189094038440c146160080e11031158583c03818282160201c224d0305180004010440c4750201c0c5d0a0858002c038440c455
  | 6, 2, 6 => 0x20082a110305180807088502cc261601c22060a4618002c0384428295163d022060a09d8082c010040c146000102a11030514002c0883428275370b00c141089d8580700819ec146230b022060609d80004039400c145160080c141089d85839038440c1461601c22140b14d8002c008502c275
  | 6, 2, 7 => 0x200422060a09d85807340440c096000104c11068515e00708818281761601c224d03025858060a05842276161ec0e060a0218087b010440c146000104c060a08545801030504e316163c40e110302585801030504e966230b09c110305185807088188e316020b00e112885980004038040c605
  | 6, 2, 8 => 0x38042206048c580001030504e2e51601c22060705d8dc2c038440c1e68c8b00e110305185807088502c2961601c22100a05d8000708818ae14503c0c22140b0c58002c0381828655001a40e680305145807130502c2161601c02060a41185878009680c146000b00e11030794587b0384428166
  | 6, 2, 9 => 0x100e110a0a54580203818280861640c22140b09d8000703024423153701c22067b0519f80708818283161601c02060a0b9800040883428275000b00e060a02140004010440c1454a01c22060a05d858e3038440c0c603a0822060a0c5800040305042275240b00e1106851800075901828315
  | 6, 2, 10 => 0x20b00e11068518002c038440c6b51601c02060a0298dc11030504e316010440c14138c5800070a058e23151601c02060a2a98082c0380428166000100e110313d408070881828dc61600422060489d80011030504e315370b00e060a021858070a05842276021b804110305180812038440c146
  | 6, 2, 11 => 0x822060a05d4d22c038040c146163380e0103051822060a0584e316000b00c091089d458072f018282160201c22060705d9f82c08818282760201c22140b0a58080708840281763701c22060a411858070881828966022513411030518583c0881828276020440c5d0a09d85807008440c7d6
  | 6, 2, 12 => 0x1601c0c141085d8082c038040c1c62401c22060a0c58591a038440c146000100e060a0214580708934285661601c2206060218240708818281762c2500e1103051a0611030504e2e6160480e110302589004038441a1460389822140b0c580004039b00c145000b028163889d408f0038bc0c146
  | 6, 2, 13 => 0x201c22060a0c58b02c01045261461601c22060a34580e110a0584e316038440c140b0b98580208818291b61601c221003051808070881828546022500e2f030518086e03844281661601c0268030318080203844281661601c220d0a05d8000403844281651601c02060a14d8dc0708818282e6
  | 6, 2, 14 => 0x440c09138c540e5e08818283161601c220c0b0c58002c03844da1650384638060a0c580e018181828316038192614108c585807009680c0c6000b00e0604821458740a8440c1460001004110302540e110305062b66161ec0e010305180869038040c1460201c2206330518902c0881828276
  | 6, 2, 15 => 0x4401c22060a3498082c038502c716163c022060a0298080708834281761601c2206049518082c038441a09600010042f030514b02c038441a146021b80e1103071808070305042176020080e11030718082c0381812216240104c1103051858075f0440c0c62c0b00e060a08580007088502c175
  | 6, 3, 0 => 0x2401022060a09d8082c038bc1a146001182a110305140878038440c0c6000100e6f030514d22c038040c0960201c22100305185807088181c1460211896110305180e1103050621761601c0c1410c1580004038440c5151600606060a09d8002c038bc281651609822060a05d8587803844c8096
  | 6, 3, 1 => 0x389802060a0c5858070881828ba62c0100e060a08585811030504e7e61601c22060a3b585811030504e176000100e1104859408ff038440c1461601c5e060a0c5800070881838175021ec0e01030518000708818122e53c8b00e110c85188c2c03844a216603845f2060a05d85807088502d1b6
  | 6, 3, 2 => 0x1604446060a09d858075a8440c146000100e2f0a0594080708818123160209822060a05d858078f844281661601c2206300218580708818291e6020b04c110302580004038441a3a52c01c22060a0c588c2c0104526146160440c0c138b980e110801828176038440c1418c758b004038441a146
  | 6, 3, 3 => 0x20b04c2f0305180e11030520a316798b00e060a08588c070881828dc63c8100e110c85185807009a00c606000480e110303145807088502cb96230480e11030518086e038040c146161d00e6c0305189007088181a146020080e01030518587b038040c0960201c22060705180004038040c145
  | 6, 3, 4 => 0x240b00e110310d858070081828bf6020440c141385d88c110317428276020b022060489d8dc2c0381818216230b00e11068518b02c0881828276160080e060608580e1103030625360201c5e060a0c585920038440c146230b00e010a05980e01030504e316039340c14108c59e0070305042316
  | 6, 3, 5 => 0x4a01c0c14108c5858f003050422762c0104c110305180e1103038281760001c02060a05d4587b2d0440c1461601c0206060c585807009680c606348b09c1103051858e4038440c146000100e2f0307142206868504e2e60201c22060a2e98f007088502c316860440c14138b98080717be40c146
  | 6, 3, 6 => 0x1601c02060a46d8b0040881828276038440c0d0a05d9282c030504227603bc822060a0c5800040381818215160900e110a05985878088502c2761601c2206540c58082c038440c436232200e110305180ebe088502c3160001048110305140807008440c0c6020b05e060a09d9122c038040c146
  | 6, 3, 7 => 0x20b00e0f0305188c2c03ac80c1463701c2206060c580004038040c095370b00e5d0a0859280708818285660101c2206060c580eb700818283161601d34060a0859e6070881828316558b00e060a02189004038440c436164840e110305185807088502ce96000100e110683140846038441a146
  | 6, 3, 8 => 0x798b022060a09d8580708934281661601cd0060a02180f030881828176163c40e110a059858f00381828086000100e060a1c540e11910182831602009e011030518583c038440c0c6163c822060a09d80e060a08462dc6448100e010305185807008e00c1461601c5e0606851824070305042316
  | 6, 3, 9 => 0x161ec0e110317180004130440c0c5370b09c110305180846130440c1461601cb4060a0218580707818281764a0b00e060a02180894010440c1461601c02060a2e580e01088502c316370b022060609d858020881818276038040c14040c5858073404428166089340c14138c59e011030504e316
  | 6, 3, 10 => 0x348b00e113305185801088502c276618b00e110305180e9a08818283161601c4c11060598f00700818283160201c023803051800070a05842315160040c140409d8082c0a8441a1461601c0c1410959858078b844281660201c5e06068518580708a280c1464a0440c14138c5858072d04428166
  | 6, 3, 11 => 0x160900e01030518587800818282761601c02060a43d858070881a1a146000b028161089d40004090440c1452301c2206048c585807860440c146038057c060a0c580807008440c606001240e110a0594000408818182750211822060a09d808f003844281661601c0206300c58902c038440c0c6
  | 6, 3, 12 => 0x1601c22060a08982411030504e3161601c22060a1958d207340440c146160480e110a059890e3038440c146370b0225d0a09d8580700c8c0c146020b004060a0858080707818281761601c0cf60a08580ef90305042316000800e01030515280708818282e61601c22060a3b185807088302c276
  | 6, 3, 13 => 0x34a500e110305180e110305062566038440c1418bed88c07088181a146163e40c141089d89004038440c0c61601c0c1410c118000708818c0315558b00e010305188c2c088181227603ac822060a0c5858060a0844e31608818282718b7180211030504e2e6020b0041106851808940384428166
  | 6, 3, 14 => 0xb00e140b0214000401044281651601c0268030518580208a4c280a61601c024d030518580708818181760001022140b1654002c08a4c280a5348b00e01031898580708818fa146163c40e0103051800060a0844e2e50238c0e1103051800120881828175020b00e110306185807088189e316
  | 6, 3, 15 => 0x1601c0c14040c580807360440c1461601c22140b151858e3038440c0960200822060a0c5858070305184216164580e01030518580703050420a61601c02063e82189079038440c146020b00e140b085822062e8504e2e6000442816138c545811030504e566000b022063009d4580703050422e6
  | 6, 4, 0 => 0xb00e110805145811033d828276023c00e0103051822f9030504e3160201c22060605d80004010440c1c52c0b00e110303185924038440c146020b00e11031c9858072f044ba146348b00e010a0598080708818280861601c224d498518082c03844321461601c4c010303185807088502c316
  | 6, 4, 1 => 0x1601d7c060a1518587b01045261461601d64d5030518082c038bc0c0c6000b146060a09d458070081818276020b00e11068718f22c4d0440c146160080e0623885858070305042536020b00e060e0858082c038e00c1463701cd011030518002c038440c0e50201c02680305180007088502c2e5
  | 6, 4, 2 => 0x38440c14050c5808075f0440c14603845f2060a0b98f2070881828176160540e060a08580807088502c316020b04c110a0598587803844181661601c9c010305180894038040c146020b00e110318185811030504f046160480e01030518580708818120861601c22060e0c5858072584428166
  | 6, 4, 3 => 0x201cde11030518d20708818283163c01c22060a05d8f22c038bc0c146000100e1103039400040384438165000100e11080514082c03844281d6163fc0e110a059a322c038040c1462c0100e11030318580708818a23160201c2206320518587b03804281661601c0268030258082c039bc1a146
  | 6, 4, 4 => 0x370480e1103051858075f0440c096162340e1103051808070881838316010480e110305180007088188e315000100e11288594580703050b22161601c22090b0c58082c130440c1c6000480e11030514581103051842760001004010305145811030504e0a61601c025a030258082c088502c276
  | 6, 4, 5 => 0x901c22060a059800070884028175020540e1106851858070081828546160f00e110311d8082c038041a146232500e110a0598002c038040c6b5348b022060a09d858fe03844281662c1e40e110305180e112681818316164940e110305180407088188e316000040c14138c54b02c038440c726
  | 6, 4, 6 => 0x1c02060a0b9458070081818086038980c14108c58f6070881828316001200e110685145802088188e2763c8100e2f0305185807130040c606021e00e11030258082c0881838276000b022062389d42a0708818283161601c02060a0c58587803804c81461601c02060a25980007088181c175
  | 6, 4, 7 => 0x100e11068514580700818c0276021b80e060a0858dc070897428276021180e110303185811030504e2a6020080e060a0858580781818280861601c22060a4998580708a980c1460200a0611030518900708818ba1461605422060a09d8b004038440c726000100e010a0594591a038040c146
  | 6, 4, 8 => 0x20b04c01030518002c0101c02095161e00e01030318002c038302c215230b00e01330518000708818283151601c02060a34580e060a0844e316021b80e1106851a0611030504e316160440c09138b980e1103050b2316020080e1106851808f4038440c146161ec22060a09d85807258040c146
  | 6, 4, 9 => 0x1c0c141085d40004038040c1c5038440c091894d858070303042316163500e010305182223030504e2e6163fc0e010305180012038440c0951601c4c110313d824070881818316038040c1418ad980807030502c2163701c22060a0c58080700818283160101c22060a0c580e010881828176
  | 6, 4, 10 => 0x201c0211030258002c038440cae5000b00e2f068514080781844281661601c22062789d85807008181231603c0c22060a0b98dc2c08818282762301c0268030518082c00818282760001c220d0a05d4b02c2f0440c146370b00e06048858082c038440c4763c9180e1103051858020381812216
  | 6, 4, 11 => 0x1601c22060615988c07088502c316940b00e1103051858150881828226938b00e11030518585b038440c146038440c1418c2188c94038040c146370b00e11032b98580703050431b61601d04060a0c58086e130440c1461601c4c060a02180e1103174281761601c0c14388c5858fe038040c146
  | 6, 4, 12 => 0x1601c0206300218587803844981460009822060a05d4086e08818282761601c0c140409d80004038502c715000100e1106825422060a09c5cea6001600e1106851458073601828276000100e06048854082608818281661601c5e062e851808fc038440c1460001c220c0b0c54083c038440c146
  | 6, 4, 13 => 0x38440c14948c5800071781828315000b022060a089458070881828b66020b00411030318583c038440c096020440c140b09d80004038bc1a145000b00e11032114000708819683153701c2206048c58002c088302c2751601c02b50305188c2c088502c2760101c2206048c58f22c039400c146
  | 6, 4, 14 => 0x230440c14138b9858070897428566000b00e11031f54dc2c0881812276038440c148d8c58080717818ba1461601c4c110314585878038040c6061600822060489d8dc7803844ba146000440c141385d65004038440c146161e02a110305185811030304e3160201c22060a3698b02c038440c476
  | 6, 4, 15 => 0x1601e581103051858e303844281663c8b00411030518f204039400c146370b00e065408584007008440c14603cac22060a0c58082c038f80c1461601c22060a1f98592a038440c1461601c22060a05d8002c1781828275000104c11030254587b009680c146000440c0c138b94d22c270040c146
  | 6, 5, 0 => 0x20b00e11060598900708818281760201c030303051858070888c0c146240b00e1103025858070881828d26160900e060a08580004130bc0c145038440c140bb698580708818182e61601c22062889d8b03c038440c1461601cd8060a19592807089340c1461601c4c1104859858070881a5a146
  | 6, 5, 1 => 0x1601c22060a4b9808070881828176000105e060a09d4d22c038440c0c62c0b00e11030518002c0383c0c1451601c22090b09d8000700818183152301c02060a0c585802009680c146161e00e110313d80e1103051723161601c22060602980004088181227503bc802060a0c580046038441a145
  | 6, 5, 2 => 0x1601c9a060a08585878039b00c1463c8b00e110a05985824038440c8660001c2206540c540004038440c435780480e1103051800120881828535164bc0e110305185807031f428086038440d0d0a0b9858f200818282763c81004110305180f0c08818282e6038442816189598587b03844c8146
  | 6, 5, 3 => 0xb022065409d4002c0a818282154a0480e11030518580708818121761201c22060a0c58f011030504e316000b09c01030514082c03818280b6161e00e060a02180878010440c146240100e110302585807009a028166000b002060609d48c2c00818282763701c2206540c5858070881828906
  | 6, 5, 4 => 0x161ec0e11030318dc2c08819502761601c025a0a0598b004038440c146161ec0e0103171800040383c0c145001b80e5d0a085458070a059842166281c22060a0c580e117b0502c316
  | 7, 0, 0 => 0xb00e010305010c004a01c22060a0c58002c780440c1413b11858070881828167001b858070881818c46370b00e1103051c002c0101c22060633ccdc2c038440c147230b004070881828e00038449a060a0c5800f0038440c1418b001e62c038440c1461601e0611030504ee001601de411030518587803845f2060a38b0f0070881828317
  | 7, 0, 1 => 0x20b1e0070881828e001601df2060a085800461601c220604b000580703050423160001c22060a0c5b8c000901c22060a0c58006e1601c225d0a30005878038040c1460000058070a05842a2c0380422060a0c5c0094160440c1413b0000004038440c0c5000108c070881828cfc4a0b00e1103051c002c0380422140b30b1fe78038440c147
  | 7, 0, 2 => 0x105807088502cc001601c22060a0b98000008818282717280058117c81828276000b00e110305208c00160440c14138c588c2c038440c930a3800082c010440c146000b00e11033d828c0003845f2060a0c58000016044281613a9b858070881828567000000e110a05862a001601c22060a159808941601c22060a38005807590440c146
  | 7, 0, 3 => 0x79a5058070881828e00160540e1103051858071300422060a38b0f0e3038440c147230b1e0070881828e00160080e110311d80000160040c1413a800082c038440c1c6020b00e117c81828e69370b00e1103051c00691601c22060a301058070881828317000000e010305062a2c0101c22060a029c002c038440c14613000580708818280a6
  | 7, 0, 4 => 0x20b00e110303428e000389822060a0c59282c03a6822060a38b00e110317428277370b004070881828e00370b00e1103051800041601c02060a30005802038440c146000b00e060a0844ec001640c22060a09d85807008440c1413b8b0f602038440c1470001e06110305062c001601c4c060a08588c941601c22060a3800587b038440c146
  | 7, 0, 5 => 0xb004070881812c461601c220633051c0000038440c140ba80058070881818316230b00e110305062e461601c22060a151c5807008440c1404380008070881828166020b00f030881828e00000b00e1106059400461601c22140b30000e11030504e31600010dc070881828c00020080e1103051800000201c22060a28b0f00708818c8147
  | 7, 0, 6 => 0xb0f011030504ec0003af822060a0c58006e1601c2206543000f00708818283160000058070081818a00230b00e01030518002c038440c145cb0005807790040c1460000008071781828a2c3c01c22062e851d282c038440c148238000004038440c095230b00e4b0881828e001601c22060a46d88c2c03845f2060a3800dc2c038440c096
  | 7, 0, 7 => 0x4a0b004070881828e00000b00e0103181400003701c225d0a28005807088502cc260000058150881828a04161e00e1103051c0007008440c1418b1b858f0038440c14716009e0070881828e001601cd011030518f2041601c22060a38005807089340c146000b00e062e85042c48161e00e1103051c002c7881c22060a30005824038440c146
  | 7, 0, 8 => 0x58073601828a00160440c5d0a09d8580708818283129b800002c038440c4f50001128070881828c00160480e11030518002c038440c0c13b118580708818282770001c22062e85062c00000b00c141089d400047801c22060a300058010881828276000b00e260881818c461601c4c1103051cdc941601c22060a380000070305042315
  | 7, 0, 9 => 0x370b00e110305062e00348b00e010305185802038440c1418b80058070881828316000b00e1103050a8c00020b00e11068518006e1601c22140b3000082c0381828216000b00407088502cc00000440c14138c5400001601c22140b28005807088502c5960022058070881828c00000b00e060a021400000200822060a28105807008440c147
  | 7, 0, 10 => 0x58070081828a001601c2206048c580004160440c1413b0000004038440c1c5000005807088242ca00163fc0e11030518000403845f2060a3000587b038040c146000100e110305062c00020b04c11030518002c3c01c2206063000002c038440c515000000807088502ca2c038440c140b0c5c0000038440c14172810580708818ba147
  | 7, 0, 11 => 0x230b00e110317428e00160440c1413c15800001601c020604a8000807088181a1461601c22064985062e6e1601e061103051c00001601c0c0c10a8b00407818440c1470000008070081828a001601c021103031858077900422060a3920082c038440c1470011928070881828c00370b00e01030518002c7f01c22060a30005802038040c146
  | 7, 0, 12 => 0x1601c22060a0584ee2c7801c22060a0c5cdc2c038440c1413b8005807008440c606000005811030304ea00230b022060a09d8002c7801c22140b33f08c2c038440c1471601c4c11030502ce58020b00e1103051cdc2c0389822060a380000070881818315001180e110305062c000201e0611030518002c013c022060a301058070881828177
  | 7, 0, 13 => 0xb00e013401828c00163c00e0103051800791601c22060a30b00e110305062dc7000b00e110305010c2c3d9e00e1103051c002c039b022060a300058070881812276163fde0070881828e00020b00e1103031808461601c22060a38005807130440c096000b1c6070881828c941601c22060a0c5c90461601c22060a3801282c0384428166
  | 7, 0, 14 => 0xb022060a09c5cc00372500e1103051800001601c22510b28b0f607008440c1471601c22f90305062e00021e00e1103051800790201c22060a30b0f0070881828167000b00ebe0881828c001601c22140b0c58002c03804b4060a3001282c038040c1460001c22067b05062c6e161e00e1103051c58780101c22060a39a45807008440c147
  | 7, 0, 15 => 0x4a0b00e260881828e001601c0c140b0858002c038040c1418b0b1e802038440c147000b1e8070881828c00000b00e11068514006e1601c0c1410b0008c2c038440c0c6000b004070305042c00038440c141894d800001601c02140b28000012038440c145370b00e010881828e2c0101c021103051c00001600822930a28005878038440c096
  | 7, 1, 0 => 0x1601e06110305062e00160f00e110305180004038440c5d0a3000002c03ac80c145001b80e110305062c000101c22060a0c58002c03804220604b00000070881828315000b00f03088502cc2c3c01c22060a2e5d282c038440c1413b8000004038441a1450000008070305042a00002200e11030514002c7d01c22060a30000807008440c146
  | 7, 1, 1 => 0xb00e110a0584ec000001c2206048c540000020440c1413a9e458f0038440c1470012058070881828c001601c4c110a0598002c08818281613b0000004130440c145001b85811030504ec001600822060a09d800001601c281638a800002c08818282750001c22060a05862c00000b00e0604885400fc1601c22060a30b0043c038440c147
  | 7, 1, 2 => 0xb00e11030502ec2c03845f2060a09dcdc2c0397822060a3810580708818281674a0b0f0070881828e00240100e110305180000160440c0913a8b00e11030504e317000b00e018181828c001601c0c930a0858086e1601c22060a39e5282c038440c147020b004070881828e00020b00e11030518580713045f2060a38b0f0f0038440c147
  | 7, 1, 3 => 0x1601c025a0881828e941601c021103051c00041601c5e060a300058070081828276000b1e0070305042c58370b00e1103051c0004038440c140bb1605802038440c1471601c02680881828e002301c22062e851800041601c220604b1a48c2c038440c147163c00e010881828e002c0b00e11030518002c0389802060a30000e110324c28316
  | 7, 1, 4 => 0xb00e26818440c1470016008070881828c004a0b00e060a0858002c3c01c22140b30b1e8f0038440c147
  | 8, 0, 0 => 0x1601e0611030518002c038040c1451601c22f903051858070881828316000b00e110a0595282c038440c146163c00e1103051858070881926146000b00e110302540004038440c1451601c22060a0598dc2c038440c146160080e11030518002c038440c145000b00e110303148c2c038440c146
  | 8, 0, 1 => 0x82c038440c146000b022060a09d4000708818283151601c22062e8518002c03818282151601c02110305185878038440c1461601c22060a09d85807130440c146
  | 9, 0, 0 => 0x2c038440c145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd80fdd299829cc001f000ffffffff001f000fff83ffcffe0fff00000000
  | 0, 1 => 0xdbc0dbc14471422a660a732bb8ebdd243f243c007c00300000000007c003
  | 0, 2 => 0x1667d633ffe0fff1447142251005083f603f74dbc0dbc299829cc
  | 0, 3 => 0xa6605ae14471632599f58cd4471422fd8000000000000a660a732bb8ebdd
  | 0, 4 => 0x27f022ff600000a67fa73fff829cca67fa73c007c003243f243ffffffff
  | 0, 5 => 0xdbc0dbc009fc08b511c508bfffc08ba41fa51c09fc08b599f58cd6601630
  | 0, 6 => 0xa660a7336f036f0001ffddf6f036f0ffe0fff3ff800880000fdd0007c003
  | 0, 7 => 0xfd80fdd3ff83ffc51005083ff80088243f243c0000000fd80fdd3ff83ffc
  | 0, 8 => 0x51005083ffff6fbaee0af714471422511c5089447d423ffe0fff3f67ff77
  | 0, 9 => 0xa660a733f603f74a660fff299829ccfd80d9c36f036f0ffff5aeffffffff
  | 0, 10 => 0xa400fdd00001630fd80fdd000009040000fdd299829cc599f58cf6f036f0
  | 0, 11 => 0xdbc0dbc3f602944a66002214401420ffe0fff3f603f74598058c3fffffff
  | 0, 12 => 0x511f508e99820c8001f241e99029c4511f508d4471422001f000d4401420
  | 0, 13 => 0xffe0fff3fffe9cf599c58cbff836f8aee0af71667d633ffffffffff80088
  | 0, 14 => 0x599f58cc0000000598058c3ff83ffcfd80d9c14471422598058c3ff03ff4
  | 0, 15 => 0xa663a73409fc08b511f508c007c003ffe0fff3ff829ccffffffffff03ff4
  | 1, 0 => 0x511c58c94400000ffe0fff1667d423511c508b6f03ff4599f58ce9982bdc
  | 1, 1 => 0xfd80fdd00002944fd9ffddebb8ebdddbc05ac29982bdcfffffffffffe9cf
  | 1, 2 => 0xfd80fdd0098008800000003fffd4aba400a511447d633599f58cd6601630
  | 1, 3 => 0xfd80fdd16671632aee0af70007c003dbc0dbc3f60142000000003ffff6fb
  | 1, 4 => 0xa67fa73e99829cca660a732bb829ccdbe0dbe00000000027f022c007c003
  | 1, 5 => 0xffe0dbe2bb8e9cda640a711667d633ffff022c007c003aee3af754470002
  | 1, 6 => 0xffe0fff00003f74ffe052a00001420a67fa73fff03ff4d980d9c3fffffff
  | 1, 7 => 0x36f03ff4a660a7314401420a663a7340000000003f002ebb8ebdd
  | 1, 8 => 0xa67f022ffffd6bbfd80fdd00001630fffffffd667c003511c508b6f836f8
  | 1, 9 => 0xdbc0dbc3f67ff770000000009fc08b511c50894471422fd80fdd090fc00b
  | 1, 10 => 0xffe0fff009fc08bffc00203ff800885980fdd00001630001f000ffffffff
  | 1, 11 => 0x5100508299829cc241f241c0002944510050800000000511f508ffffc08b
  | 1, 12 => 0x50816671632001ffddfff814a8ffc0020299fe9cfffe0fff090fc90f
  | 1, 13 => 0x511c508a09029c4003f002c007d633ffe0dbe00980088599f58cd667d633
  | 1, 14 => 0xffff022d4473f76fffc52abfff3ffefffff7bffff3ffeffc0dbc3f673f76
  | 1, 15 => 0xffdcffdbf671422fffc022bffff6fb0000fdd3f670002f77cf7b94473f76
  | 2, 0 => 0xdbc0dbc3f603f74026002200002b54dbdcdbc800fc90fa400a513ff029c4
  | 2, 1 => 0x3000544fd42b537f52af6fff6fbdbdfdbce9003f74ffe0a7300003f74
  | 2, 2 => 0xdbdfdbcfff83ffcfffca73bff836f8fffffffc0000000fd9cfddbfffc08b
  | 2, 3 => 0xdbc0dbc000002100000fdd29983ffc02630227fff3ffefffffffc0000904
  | 2, 4 => 0xffff022c008c009fffc52abff736f2fd80fdd36603f74fffcf7bbff714a2
  | 2, 5 => 0xffc05280000c001511c749b6f03ff4dbc0ffd3ff736f25100fdd3fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc12fc0388938cce3ede0cffffff00fe36fc0ff8dbfcce3ede3f388938ff
  | 0, 1 => 0xc3c9c3ffccf3cffe224e000330c3dd3c363c000724033e224e0007048703
  | 0, 2 => 0x3fc776c733fe36fc03ccf3c22e32ce3fff04bfffc3c9c3c388938ff
  | 0, 3 => 0xe2241ccfccf3f331ddb1fffccf3c00fc1203ff88938cce224e000330c300
  | 0, 4 => 0x3ed03fff048000fe36ff33f8db8cce3ede33007240ff3c363c3fffff800
  | 0, 5 => 0xc3c9c0000fb4000f33cf3bbfffc000e1c9e0cc0fb40f01ddb1c0007240ff
  | 0, 6 => 0xe224e0cf8fb78ff1c12e3f30f270f3e3ede3ff8fb47030000fffc7048700
  | 0, 7 => 0xfe36ffff8fb78ccf234f3fff8d80003c363c338893800fc12fc3f8fb7800
  | 0, 8 => 0xf234f003ffff0f00c020f33ccf3800f33cf083cff7c33fe36ffff8003803
  | 0, 9 => 0x333f04b800e224ffff88938c0fc12c0030f270c0ffff1c03ffffff0
  | 0, 10 => 0xe000fffc0000733fc12f0000000f0f0000fc0388938ddfffffccf0f27020
  | 0, 11 => 0xc3c9c3f7f04b800e2240003ccf3c20fffffc0380038001c121c03fffffcc
  | 0, 12 => 0xf33cf08f88930c01c123c3f88038c0f3fdf3ffccf38201c121fff8cb3820
  | 0, 13 => 0xe3ede3c3ffff8ccff3efc8b8fb70f000c10373fffff00ffffe3f38fb4000
  | 0, 14 => 0xfffffc8b889382201c90003ffffff0e000c003ccf3c0001c900c38f278fc
  | 0, 15 => 0xe224e3340fb4022ff3efc8c7048733fffffff3f8db800fffffc8bff6fff0
  | 1, 0 => 0xf33cffffc8d3800e3ede083ffffc22ff3efc8b0f278fc1ddb1cc000003dd
  | 1, 1 => 0xfc12fc0c00038fffddbfc00330c0dcc3c900038893bddfffffff3ffff800
  | 1, 2 => 0xfc12ff740fb40fc0000003fffffc22e000e003cff7f33fffff0c8776c730
  | 1, 3 => 0xfc12fccffffff320cc30f70704870fc3c9c3f3f04bc0000001fffffff000
  | 1, 4 => 0xe3ede3ff8893fcfe224e33c30080ccc3edc3f3889380003ed03f00724000
  | 1, 5 => 0xfe36c300330c0cce224e300776c73fffff1c0c70480000cc30f33ccf3800
  | 1, 6 => 0xe3edfffc00038fce3ede0838893c22e224e33f8f278f0c1c9c003ffff820
  | 1, 7 => 0x1c0f0f27ffffe36ff338cb380000c1037400000330024003c330c3d0
  | 1, 8 => 0xe3ed03fffffc730fc12ff338893f33ffffe3c0776c000f33cf0830fb70f0
  | 1, 9 => 0xc3c9c383f04bf031c121c000fb40ccf33cfc8fccf3c33e000fffcf0d8703
  | 1, 10 => 0xfe36ff000fb47ffe3c90003fffc0001c12fffc00007ff0000000fffffc00
  | 1, 11 => 0xe32cf08b88938c03c123c0c00038cce32ce00000000ccff3ef08bfffc700
  | 1, 12 => 0xe224f000776c7321c12fffff8dbc00ffdb0003f8db8cce3ede3b0f0d8f02
  | 1, 13 => 0xf33cf0bf08038cc1c361c3c0724733e3edc00008900001ddb00c0776c722
  | 1, 14 => 0xffff0333ccf3ffff3fdf08bfcfbfeefffff3bbcff7cfeffdbc3c3fcfbf22
  | 1, 15 => 0xffffffcbfcfbc22f3fd0003ffffcf20000ffc3fcf8000f33cf3bbccf3f22
  | 2, 0 => 0xc3c9dfcfc043c000224033000003ddf3fdf3c80090f0fe000e333ff6f8c0
  | 2, 1 => 0xc020c07ccf3c2ff3fdf08b0fb70f0c3c9c3cf8003f00ffffe3300003fcc
  | 2, 2 => 0xdfdbc3c3ffff8fcff3ee333ffff0f0ffffffb800000ddf33cf08bfffc00f
  | 2, 3 => 0xdfdbdfc000003110000fc8b8893fcc00c10377ffffffefffff3f8000030d
  | 2, 4 => 0xffff00cc000000dff3ef08bffff0f0e32ce0830003f00ff3ef3bbffffc22
  | 2, 5 => 0xffdbf0800304011f33cfcbf0f273fdc3c9ffc3ffffcf2f010fc03ffffff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 304 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 304 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 304 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 304 then wireAt i else 0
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
  | 4 => 21
  | 5 => 1491
  | 6 => 2713
  | 7 => 521
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfcf5b667f743abf9f4df53ebde0a3549cbf2de12c8a48889c719f46ec4ec36abc3926793bd024623926865c18a0a2b4a891920eb729a27276f50a2ea60a71b0236f7d0e119a2abd610ab7c89087e35d30044c40f
  | 5, 0 => 0xaefac990aba712b0ab94ae50ab1671f0aae313a0aadb2720a78a5e60a750a1b0a2e820009e9bf4c09c0e08708e9c98a08dcb3a208d368c208aa262b085fda100817deec07adea400788c3130759f84307255c6f071881d106e2a37c06deac6b06d7d66a06d5902f06d5392f0679b1db067363c4064204ff0631958a06160c1305d426ab05ce205205ab89c105a5c9fe057737f905373c0504f2cad104f263440433c456041b675c04048be203dbfff603d7736e03c20360031a2e0702c265e3025c82580243d8e001f74afb01e4891001bc789601ba4fa401904af2011c541301154d8a008ee56f00894d0100609f72004ec2f10032935a001b7b38000d4ddc
  | 5, 1 => 0x14e70acb14ca00b81494d432147c12551449b93d142e88cb13e422da13d3852f13c5f6e11356e8661342562013188c8813159bae12f7bd9c12f3181e12cc991c1262545f1261b5ef125bc8b6124c376a122f64df11d14bea11605f75110c0a691100af7810d22a3410c0150510a41f40105f55700f8615460f4bcfd40f49110e0f051d200ed6ae340ecf330b0e4895e20e44e3c10e4352c90e10540d0de4511a0ddf9e9e0dcd896f0dca111e0dbd2b1b0db83fb40d6468fd0d1a5e3d0d1520d30cf7a48f0cf157e90ce839d40c9ff1300c7b89150c724d600c6de8300c499fd10c493f0c0c03cedb0c03b62f0b6b923e0b4774bd0b405e880b23c08a0b016736
  | 5, 2 => 0x1ca9590b1ca852df1c84efea1c82e6021c8009fc1c6cacd71c55df471c50a1dd1bfb875d1bbb51df1b9037ac1b5333741b44f6fc1b205ed41b03a2cb1aff75521af3cd3e1ae8b3281ad5ff031ad5f1001a9a06be1a5963931a2cc6a91a2241e11a14db371a0457e619ec90a019ce149e19bb4ab019b52cb419b4d4971990c50c19893b271936d610192a854d18fcc35f18d1728818b5248d188ae8a71829dd0c17c851ae177657c4176c299d1768e0411765752517468ce1172f54c416e96b4a16daf36216cf8eec167dc4111662af0915eead4615e5866a15ce4e4d15ba52b415a6fd3f159a88011597fb3b15880a411573651f155e6b9c15384e88151d61a4
  | 5, 3 => 0x27131fcd2709e2bc26c9c67d26b1d8ce265a07d226270fe82615c70825a0e821259d7a8325925ab2258c181b25759b192562a32b24f0f5ea24e27e4924ce4b5b24928293241c68ee241bb48823b08f0e23ab945d2315f9de2314e16022b88f4b22a9552b229f54c222822d61227d5361227b4e7a2278a65f224f8897224589f522421122222124ba2206e0dd2200018021f31bd321dc39d821cebffc21a61fdf2176ef0021641cc6211932c62117f4e620daedd02069408f205de5031f9c9feb1f9b72691f6815de1f3b57a41f1d8d321f1870201f083a181efcd5a21ee5d9171e8f1edc1e3f81531de880521dc7e8e61dc541f11db168d31d4aa85a1cdac5a9
  | 5, 4 => 0x3182bd7a31756f4a315b8518315a6c9a315352f3313242ca3112545d30fe1a8530eba267309806d5305146323029c4c72f91cb3d2f616f502f2513772f1fb3102ed820f52ecabc852eb5d9502eb2e14e2e72eb892e590e3c2e48ef092e178d262dbfa1682d4076292d1e3ca02d0d630f2cd27e2b2cb9a7fc2c724c562c5878b82c4feabc2c438e7a2c2666952bbb40a92b42706f2b4228162b3ae9632b36e56a2b18045b2a8ea8492a70dcfd2a13cd762a1166e829ad69902980bc36295600b629126df628bcc5ee28bc154928ba3aa628b7994628acaec4286e037c283b23ce283844692838044427fe20cb27ea96fb27e487bc27cd1af42779795527310a86
  | 5, 5 => 0x3c413bef3c16750c3bf7694b3be8d0a03bcabbf13b9d39803b8e36f83b76a4603b576e793ae035783abb3efd3a95bee73a8c67b23a5b7fbe3a4596ec3a1804003a05c25039e94d9539d37ebf3987b3503980749d394ce7f2392b613b391646c438fbd88938d4338338bb7e8a387b3814383be46c37acd4543793a851372dadf43723fb853706819d3701a0833681e8be365bc01735118975350ca23d350a50a03504006b34e6eeb234c0bed3348f89b03453ad4b342bc4403418bfb734101b7a33b42f11339fe46933860db4336e0655332809833303873b32f2dbec32b6421032b2eec2329e23b33282f93b327aca7b324bcc6b3201f2cb31d40abc31ab2644
  | 5, 6 => 0x4849d64e4835197947c4ef7f47b1c639472244d44700e1144660b717465417d64643aaf24643a3264617139e460eca4245db1c05458d5a8e458c0f394579927d4533c8dc452b3878452262d844ed9d2244ada12e444bf286442bd72a43fbaa63438aae084384b52f4360c3c24322b9324306094c42f3f83442c3059d4240637f41e96a3f41e1173541c92f3c41bbedcb41b3bf16414dcc3641438d7a4113932c40c8f14a40be3e8440af656d40a7249a4085e4eb405cbf7340502c103fbd2ffd3f97a8c93f6bed2a3f141d0d3ecd4c473ebd2d143e8d77ab3e87fe9e3e5b341a3e35ba613db76ecf3d8c702a3d7b3da53d3d34463d3147213cd658e23c779106
  | 5, 7 => 0x531cbc1b530894a852e8e528528a15e45288fd665251dd195240c70c5210d4e751e3827a51ca406951a54ed15179434e5118ee5551174c0250ff173450ee03d950a6975b5095441e503fdae84f772c1a4f0e7c844ee66cbe4ee1da4a4ed9d1df4ecfc51b4e70f1a84e4cbddf4e445a544e0862bb4dec89584dc004ff4d76e3a04cf6d8ee4ceebcb54ce2e4394cd18ba94cb866b34c8f96a74c74ffcf4c6be4994c07c07d4be1336a4b8e0a784b88966f4b8698574b83a3924b7507074b60467f4b108b224aefb8ca4adb4df24ad762784a86c7294a5a24ef4a480fc04a18400b49edb35d49b455d6499cf9b34970f8c3492b551948eba79f48dd25c24863ded2
  | 5, 8 => 0x5c00e9cb5bd707685bbaf87e5ba78e0d5ba028a85b9dc6c55b8d1dd25b793eeb5b1087965af93d455a59f2075a428ab65a1d4a6f5a066ff159d17d9f59d0ad1359a9055e598986e75983f29859648c8c594b55f159114efe58e3602158be7dec58b10c455885e95258611359585492d958457adf583c86fb582f2b4557ef2f5157cdbc1a57c103ea57a2886457709a83574afe60572ab3cf5722b0fc571708795707189557056aad56bd4f7356ab841b56a251e5565e0ced565698f456485ad655ed4bb555b1e4bd558044c655785cf05557dc2355241fa454c728b654b2e36d54b0be2654216cb853a9c0b2538d8d35537a47575358a38b53541b08532c942e
  | 5, 9 => 0x66fe6eb066cd0e7f66af0b7066ae3f21666b8e20665f90e96652898365d6154165c4471265a5115d6569ad8265557a946532e4e36511dc8664cc60806437be4764365e7563d914d163cd6f5e63752b2c63683891636457a06351d3b363429993630e52f562c9405b626d2e2c624c96a162329e29622b5f7661eb4bff61d64c1461d0e1bd61b9365c6185e877616f70b1612e177b6110a6d760e5143c60e1830160df8e6f608e5a0f600139965fd49c0c5fc0e35b5fb68df25f9de0cd5f7a55275f5a376a5f00e28c5ee314515e918ebb5e76b5865e07e6b75e0395e05dbabdb85dba1a925d63188f5d5ce6a85d5a95c65d1aec6e5cbf0c495c5571755c0f4467
  | 5, 10 => 0x7040a74770409d356fef987c6fc1fd056faea3836fa443de6f877d846f57879a6f49388e6f4781906f2519a96ec688d96ebd32466e8cd79f6e059f626df5ee1b6df18dc86dd652c86d4fc2ea6d4eba986d3f931d6d3a62d66d0f48a36cf9a7366ce020e06cce0bb16cc74ff46ca921ab6c4efa556bcaacde6bc9574f6bae8c476ba2a17c6b957f476b7f1a696b6a5fa76acfd23f6acb8a7f6a9579c969fe287369f9fcca69f6105169ec881f69dd2fef69ba9a3e69a34aa669a0bde06945f32c69434482693590696925dff168f3745068d1125968c9c2e868bf73a268a80ca867fd776267cb2b3067cb278367ca4eee67877e206750f5b6671652176701b7d4
  | 5, 11 => 0x7aba9b737aaf3da17a8a3f547a752b427a6e5d1b7a5b21e77a4813b179bab35d795ad77f79284dd67919ef33791115b978de3ab6789f02967853eb6c785141c8782aefd2780dce5077fefb5e77b94d2e77b4570277b3ad3d777e7fa6777b1ba37769cb36771c6f4d7715564a7706ac3a76c3575e76ba14b1768490e77681be027658e1b975d782a175d482ab74a51c2374961ffa74783600744376e474354bba73cfe832734188677328d06572ebbb4d72e784f172e63d1572b054c3728d54bd727e1a9d722a56ab72239368722317f8720e44be71ce04967176d6de7174470d7167d63b7155c10c712d90c971179fe970d7a3f570cf79f67088b9867063a8ee
  | 5, 12 => 0x87935f04876dd91087447962872fce8086ae051f866b1fce8658c14a860ab57085e2e15985ca598a85925003858f83848574cc5b855ae1848534d0678520a87a851870d7851078a88505bbe2842429c48404028783d9945883d52f2883b0e6c98354fb0c82682dc9824b0184823f9d0e823c89e3822279cf81ae00a881502083813e5c6f8128489e80e740b88084a654805e468080351687802c42147f9b4c467f83b9ae7f4b33147ef93a3e7ee2d7427e0c18577d71f8a17d67b6d87d315cc97cecc7757cc86b287c98a8be7c84b6197c70bd9a7c2adaeb7c1ba1ea7be437497bde9db27bc379c27b8d443d7b8b10397b85379f7b1b12147b1396eb7b09735d
  | 5, 13 => 0x90e1466890d5e1f2909138569082151d8ff34bb28fd9a0018f9b1fc68f95abbd8f5710b18f3c2c328f2901af8efdd9068edd53068e82655b8e5929ea8e5577338e37d8ff8e289d6d8e01ae768dce981e8dbf96b98dbae2ea8d7e08278d1f09698d127da48d02b3888cf2f4b08cd6f1448cb85cd68c91350c8c8eefb68c78f7fb8c61e07a8c5118cd8c322c8f8c1495b78c0fe4ea8c0accf68bf98ae78b6b96578b627d2b8b283a718b0df6628ae9f57b8aabc59c8a78483a8a6ce3c48a612d248a2428ec8a1d119a89ae069289ad05ed8969f5cb895083b9893990628906c53088fab27088f6346788d198d488bab67c884bff7687b9c42387abcd6587992939
  | 5, 14 => 0x9e22fce49e1a2e6c9df0eca19dea47c89dc336bc9db692169dac7ce69da32f779d7d0e009d586b3f9ccb933a9c6e28a79c4dfeae9c0dc3009be783459be312679bbe40239bae54b69b36bf199b350bf19afde1659abde5719a604ddd9a5570249a32c9679a1157aa99807f6f98fa57c198bdd37498b65a7e98b51f8998154a9797a385e7977ed022976eff3e976ae5dc96e997f396c6469996ad569696a29e9c965ef26795d3acef95b6cf2b95ab4edd9595f0069574e64f954c501f950865d89444d5499426d19d9420b7f893b5cbb1934c208392c9cb4b92a554439268d7bd92564d799200728791f99ea691dfcb0891a005f3917d68a3915ea69f9142868b
  | 5, 15 => 0xab0b83feaaf442e7aac81864aac05e45aa85cc87aa66cf92aa3fc014aa396031a9d2c0eaa904fb5da8bc0079a859e0b9a8465e01a835d8cba80fce0ca7c7bd04a78309fca6ab7a7fa67a8be9a67558c8a65d8b7aa650439aa601c7a3a5e3d8cca5bdea6ca541848ca5047a27a4f2595aa4d271eda4c7a689a49b6f5da4549e97a4344b1ea4307046a414c9fba3e2866aa3ae2370a36252a7a33fbf13a321f8a8a2d6c4c2a2d344a7a2b2fb03a29c77e6a2854412a24d1cf9a222caeda1e938eda1bfe03ba19955e3a17fa645a1158948a0819797a05a27c3a03097d3a0195236a004e2a59ffeb5c59fb109c59f6e42379f4bceb49e8bee859e7f39d59e41ecf1
  | 5, 16 => 0xb704a273b69e9e52b6674203b60b6c3eb5f40ea4b5be80eeb5990c84b58eab1cb579ded0b56709e3b55825c8b546aff8b4f3b722b4e58fd4b4ce9022b4ace44ab495ced4b476df84b4692c9ab457176bb40653dbb3e3559eb3a12fa1b380006eb36133adb34a13a6b2989bd8b26d06cab25fe0d2b258ddf9b2528e3cb1ef0574b1c9b71eb1c55dadb1b3b914b1b0a5e9b10fe8bfb0fa02f9b0e693fbb08fc070b08b793bb076c7b5b03b1e2eb022c582afff11a5aff5503bafceb0c9afb050b2afa62509af95a8cdaf4db812af424680aef438d7aeeb49a2ae6f0f8aadfb2fb5ad80bed4ad675019ad616466ad47bf7eac47d0afac1f1ac9abcaf576ab52b9b8
  | 5, 17 => 0xbe3b8e9bbe24420dbdeee611bde453d4bddd0b44bdc6533abd9cb973bd971515bd85f93bbd66a8bdbd4c0727bd3ffb24bd041822bcf7ecd3bcd9d4febcd0cbafbcb4dec8bc9cf2d8bc4b0027bc2688a5bc06bf5dbc063a07bbdcca76bbb4567cbbae6b10bb90a296bb90a1b4bb8351b9bb63f907bb3c566fbafc5a7bbaa4897fba4ee293ba4e7b06b9e8ceffb9e0ffcab9dd458cb9b6e6ebb9af7d0fb9a11e6cb99cb93cb99c8cb2b97870ddb9727027b971727fb930bfddb92749afb8e33a68b8d828e2b8904d17b8854b4eb87cd21ab85ad2ddb84cf1a5b8460a9fb846084ab8265d09b7a4d33eb79c8583b79561c3b7624c79b755151bb7189058b708ed3b
  | 5, 18 => 0xc90503aac8f49b75c8a09666c86e73c7c83dc321c816ee62c7e6a9a6c7e24476c7bdfc17c790afb3c775050cc714a5d8c7034cb2c64a81d2c61f138bc6197f3cc5ca0029c5bad5c6c5a03213c5767e13c54f354fc51e9ac5c4c06c25c4b9b6a5c4b9a2d2c4b00cccc4822e3ec46b5bcec40a112cc3fd2b94c3d14e93c3a4ada4c2d230bdc2c6cc47c2c3b91cc2a2362bc26be820c218b084c20e1addc1e2b9e5c1dcc3c5c1d868f0c1c9fff2c1b1900fc197b7cdc18bcd7dc168be4dc15d59d7c14269e5c133206bc0d23dcdc0c71d0fc082e848c0268ea8c0107c6bc00d6940bfe16f0bbfe13c53bfd219f4bfc739c6bf26f85abf1e9a27bec194d2beaa0072
  | 5, 19 => 0xd4006100d3fb8fcad3abdebbd3a86724d36425ffd3449814d3223f76d2a9aeb1d24773ead24760add22b3c0ed20ec3c4d20cff13d1c138ffd16076cfd1104c56d0af9481d038e5cccfe76057cfaa1f86cf9a0f3ecf80e868cf78aba5cf64823fcf41ec8ecf0d3739cf0195c2ceb8daeaceafcca6ce771fc0ce4803d2ce46c5f2cde81c7ccd9ab2e1cd51a13ecd465a36cd40efdfcd2a5d22cce6fd5bccd84806ccb95bc8cc971423cc5cae11cc3cc632cbc83e07cb8b020dcb5c4e35cb17db52cb17515ecaff7773caf412fdcaddf8aaca9c4201ca887a43ca270201ca1c3c8fca032d45c9eab664c9e6853ec9df617ec9b3c0f6c981e1a9c941e5b5c90d48ef
  | 5, 20 => 0xe1cf07fae1c3a58fe1be5abce18a234ee186cacce17f02cde14790c3e129d644e0af06a6e090c5ade04da2f0e00f53a0df144330df035b83debc6972deaa2c1dde91384cde45c14eddfd62dfdd4d27fddd40b9addd3e12b8dd1e925add076d0fdcf98aa8dcb6bbd3dc8d2248dc3ce2dcdb8be570db453c02db28131ddafcffe3dacc043bdac9b602daafb3eada72b099d9d68b4cd9ad9642d9a45385d99a8efcd975ad84d956999dd94e63f1d93d930cd848c9f9d7aa0976d752f77bd72e22c5d6ef288bd6dd135cd6a05dc2d6743f34d619e711d6010033d5afc412d58f97c7d58b654bd56e3695d54bff92d51f41ebd51358c8d510cc02d50db8d7d4ded9ea
  | 5, 21 => 0xee84913aee7e32e6ee1a033cedd5f5a6edc5644ced814258ed4e6fcaed4d574ced38722fecf10537ece5e1a8ec93a7c3ec7e12bdec42ee19ec3278c3ebe18f8beb970a73eb8ec6e2eb630af0eb58558fea826e16ea6f1e51ea1036a4e9ce3730e9b41182e98d6352e9782280e9263a57e917a1ace9118f75e8bd0804e889e4fbe8653708e857105be842d56ee81d7f13e7e24cd7e7bb38bee7b08ef1e6d772d3e62aa995e606b828e6002249e5ea4f96e593010ce54b4930e54b2b8be5229e96e50b2b79e4e40289e4aa83f8e46a2992e4636b81e460ee2ee456fecee43552a9e3dd81ade3a7d25ae369c3bde36949e7e358e402e2f94af1e1e4f9c4e1e40ef9
  | 5, 22 => 0xfbaa2cb8fba6c52bfb925860fb7b8eebfb0707bffaeb6f45fab1a93ffa9d0b30fa7c18d7fa5d8123fa4f2c43f9ffa016f9be67b3f9a6ea54f9554ff5f906b747f900cc70f8726b74f85d613cf83daf09f7dd9fc9f7d59458f776e0ccf71f0fd0f6e5f8eff6d9f90df6c5c3adf6acffcdf6955b3af67f5264f586b710f57a9e02f5735f4ff55c12f7f51e4bedf51cfe0df4ce8216f4c71e35f49cd5bef47c9a06f45fbf79f42fdad0f42eb5ddf41ea10df40e3efff3c27c3df3bc0d98f3614bb8f336f008f2f48b35f2acb394f2a8cb16f2a86389f289f3c0f210bb7ef195cb27f0d5adfbf0301a86efd9a817efb05913ef3f81beef1af435eee5c69eeeb8b239
  | 5, 23 => 0xff8779d1ff6f9818ff5b7c5dff434487ff3065b5fec20aaefe866bbefe461d0efdf5e44dfddd0550fdbc2385fd6b0c1afd558446fd10ef08fd0ecee7fcc33ed5fc4724a3fbfe9627fbc70d96
  | 6, 0 => 0x5cddb0305c51afb05c2e5b805ae6512058fe465058daf0f0586193f057b9d400574b3cc05616d1d05427a1e053fdb7b0514ee4f0514dc9304f2634404bf074c04720567046593220442fd7104407216043f57a204048be203eeb46a03c6187803c3920803987ece0395f69d0392b8e9038fa5be038afbb3035bd33d034ccd5a032dad78030e2f8402ef017b02d4e18702ccca4002bcc420029534ea028c7e8c025a0a1d023daa8c022a85e8020b6cf901f3378f01b79836017fbc310171f03a01675cc801487c400101d65e00e448e400dd86bf00cb9b6a00bc5e4100b52a2400abe18f008d27380072984b007238fe006e62e8005a20ce004573bc0031787d
  | 6, 1 => 0xc1d021b0c11e55d0c03cedb0bdc0e820bc014940bbbcef60bb393cd0b7b6fa20b68079b0b61247a0b432dcd0b3ec4b20b2e982f0b1c48310b0d76590b0c4c850aec0c210aba589b0aa458a50aa1e3370a95e4cb0a745a140a70bd760a55905e0a3536890a22e8a00a15646a09e86dfb09b64d6d09981bec097b2278092d16930927d4630923517c08fca0ad08ed260b08d2d43708d19b0608a82a7d089f7fb4088e27220888f35c087669c5082d3bb00815841d07baffa207a4e73507a03ef107644e85075ac92806e1bf7806d7d66a06c55fe706a6168f069e79d90696323206922bef0670d3020641460f062f2ed106160c130607c63505ebaddc05e9081b
  | 6, 2 => 0x1252c02112483c3f123f239b123608d911fb318c11f4d78c11eaa6d711d7113011c562a211a9671711a8692e11a0cde811978d8411958b271187e5fe117b9b0a115fceec115be935115886ef114bc4d2112d08c5110ad0fb110a812c1101e1dc1047ecf1102f1073101459470ffda3820fef147f0fb99ff60f9401e00f73c17c0f6bdd990f65f3c40f49110e0f2a314a0f1cec940ee2522e0edaa5e30ea237130e99663f0e88dd680e76891a0e7023560e5616a20e28fd9a0dee37fb0dbd2b1b0db58e820d955a9e0d8eb3d30d8a78630d7a2d860d15dc7d0d11beba0cefb4670c97f5190c8240e80c6b07590c678d7c0c66ede00c41349c0c2e373e0c22a772
  | 6, 3 => 0x196f1ee6196b3a7519592c14192a54c919011bfc18eaae3018dd5d5318be58b0186784b2184a1d881849264d1845b2d3182df935182aea38180f9773180d1c1017da745217b6732017acad22176b1a411736ec31172f4eda171b592b1700d79216cf8eec16afde93169343671673e043161cc14315f1ee1115e1e69c15d6ddb415aa106a159a88011591d69014f99a1c14ef6d5d14c6599714abc54614960e58144c242c14313dd8141e8cb0141d802414094a48140197f113e581fa13bdfd7813a479c8138566b51377275b136e2c6d135a7989130e81c812f3181e12e6002712e1a01512d89e3212bc980612b790a112a2c9fe1298a23e128872da12550207
  | 6, 4 => 0x1eeef0571edc98511ed806971eb522651e887bda1e2cc11c1e2128a91e1b95bf1e0f2d521e0a5f821de880521ddab7b31dc24d771db5c6ff1db20a241d7bf64c1d564c401d3667181d2777031d26e0d21d244a2a1d0bb3ba1ce801721cd7ff681cd0dba81cb5ae901c8765521c8009fc1c64df9f1c2f5b641c139a9b1c0fb4e41bfb19bc1bf470101bd883b61bb76bd81b8dc8a21b7e4da71b77164e1b6caeea1b5333741b4849f21b0ddf0d1ae8b3281ae6a9b31a8df55c1a867e521a720e0c1a63140a1a6000df1a4df9681a4d739c1a35c4a81a23af791a239c731a0df8001a059fce19eee6f019e7a4b219a50bc11985cda51982d432197e6ec919790b88
  | 6, 5 => 0x249a1512242b138a2405ca6c23f7e92423e9c98723e4b28e23e4002023e2980523cd840723c6430a23a286aa238fdf00237bf7d22374b1e82372665823709e96235480e72314e1602312c33d2301f35422fc448722f97e8222f8830422bc7a4a22b88f4b229797a22291ecac22905ac02278b91d22630b5e224a02d2223807c6221b0c022215580921f5701421e5d39421de019b21c5676821ba2313219303ce21641cc6215307da2132ce9420cdfe1420c68a8020ada2c3209b4ff6209a8d41205ba72a2052bcbd203837b62038078e2027a28a20062a6e1fb3fd691facb8561f973ac11f7618bf1f7293ff1f7033c91f6d56951f54f8f71f2e1e481f17085a
  | 6, 6 => 0x2ac37c4c2a941d432a8ea8492a7025722a64b73a2a1e0ef02a14fa3529f0a6c729ea8bf929e769c929e43aaa29c39fc3299096fc2976bc8a297347f9294120d8291d9294291b2301291a667b28f9de4e28e50da728bc15492849e3202846b1d628436f922842b0512809ad9e280735972802d1d127ff330127f6552627e487bc279bcd21276b1910274709eb27444f1027396d18273657012723449527001f7326ed09f426e2691b26e19bf926cd203e264c1469263fe70e25f1033125df50da25cf3be725aa274c2593dff3256ed3c325665cf925631d91255da87e252878ec251e7d0d251cb6382505b50724e27e4924c565e924babf9624b96b7d24a2270f
  | 6, 7 => 0x30321a8b302f8ce2302c79b7302b5ca53029c4c7301552d12fb5da7d2fb357da2f7931982f64f1df2f3058612f2a99192f0ee2af2efa66f42eea24e32ece6e812ec64b472eab1e2f2e9caf902e9663b42e795b1f2df243902ddfeca12ddc104b2db5bf032d8b6c982d532f8b2d1e11ab2d08502e2d0759802cdeb0ac2cdde00d2cced7b12ccb24ed2cc6641f2c999f432c66de412c5399fb2c2ba6c32c23827c2c07b85d2c06f89e2bf7955e2be709d22bd5ac642bcfdbdf2bcfcd602bbcac362bbb15d22ba742a72b8ed06e2b85c7ea2b7c8cba2b7765592b4d31872b4228162b3ae9632b3769652b13ed9b2b0d5a4f2ae9c1002adf57cb2ad6e9632ad31241
  | 6, 8 => 0x3527df7d35218243351e7a0c3512ab783511a85735067a053504006b34fc63d234f86ba334ce228b34cad06c34bc754634b9cfe634a85e03349e05c7349424f734919fa3348c7616347798fd3443f9a43434db8e3400e6f333ec86d533ce93b433ce2c5333b73849339d354d338dbeac3374502b331e190f331424d132fec80632f67c0032d0195632731c7c326b48d632510655323d745e321321f331f4d5ad31f25c9031d9a89531d28e0831c77a733175c2f431684e1f3165f221315a6c9a31568d0c31531556314ac05c313ff6f1311dcebd3111c7b130db267130d6ffe230b5a7a7305d61bf3050d727305067f7304f465f3042cb2d303c473e303af158
  | 6, 9 => 0x3bf267513bec054f3bd19a6c3ba6b5dd3b892fe53b76e4a33b71d4df3b6bce423b6818073b6455743b576e793b4e8abb3b2f21e73b2eca0a3b28c1d23afd23253ae9ce7c3adc66a73ab80dc43aad94143a88f4e13a53ad593a2b1dd03a1ad8d53a0192de39e72de239e4241039b8682739a7346139875912390907863904469838f6a34138d108ad389a511b38821eb738496a3437ebb3b637cf744d37ccbc3337ab080337916e36376b27823763c881374878f837397a4e3726836636ea1f8436e414cd36c63be93654b14c36548e2636305869362eb249362be7c5361783c235d37acf35ad773a35a2d593359b38fa3593237a35931a58358a281935832171
  | 6, 10 => 0x42d20150427ae599426df203424fcb66424fa5db424539e54232120f4220badd4206eb6a41b6074f417a38c5417498d440f974af40cf1e2140a1732b40a124cb40594fc7402c7a02401bafd94000f4103f986e383f910f373f800fc03f66c1043f63e6a53f4a0a253f485d0c3f42ac8c3f39e39e3f21fffe3f1c8b1c3f115b833eddd4833ed68a613ec97f633e7450373e72efb63e6f38e83e6bd96b3e50f8593e2feb923e084d953de21dbd3dc55f833da13f273d5213f53d3a40dc3d33c0bb3d20e91e3d18dc803d13f9bb3caeb6f53c971ff33c6da0a33c699caa3c4e40543c3b6c713c21130e3c19cd8b3c19bdd03c16750c3c08d0233c032a9c3bfd3191
  | 6, 11 => 0x4832244b476ff342475dfe6b4732e438472d45c84718224646ccef4046c8754846b0fd4046a41d8946824c8346671f6b464c7b3d46338f6c4620bd9f4617139e460f770545e89c5645e3f09545dc8d8145d2da7a45cfb2b645bf42a2459c1d88459b730d4588c8fa457f0588456d393945448baa4529a007450e77d2450c8b4a44e6008944dc41d944bd1c3744b42f5d44a60495449ba07f449a3c864496e360447b870a446db6224452890a443616d9441f0b1543f29ca543eb9c0043daf33c43d9318343b3e32c43aa6ef04391b9cc438880b24384b52f438160874380ce224360c3c24359272943560888430718c442f49d6e42dadaca42da53d042d9b031
  | 6, 12 => 0x4f956a084f9553574f45f8dd4f3abcab4f1728b04efde8224edf0f574ed2d6c44eb8e0a84e69fea14e3cbdbb4e3c670c4e3499d14df0b5984d8837c64d868cf94d81105f4d78c9c54d6c54754d694edd4d42742e4d33ce374d3066ca4d020d7f4cf6d8ee4cef03354cb46cdf4c7768a74c6d63364c6bd4274c6a6d394c499bb24c4079e34bc814f04ba6bac14b9c3b594b4df22b4b38b29b4b0df6374b0a01de4aeed4c64aeb4c6d4adb4df24ace7af14abc2d084ab32bdd4a9c29114a9b806b4a9369ef4a4e5b5d4a378aeb4a37336b4a24966349c118cb499cf9b34970cc8e49708321496d75e849640bbe494432ff4921f1e148b5762148b26129487a5824
  | 6, 13 => 0x561905c955d2806d55bdcd8d55bb59ff55b57e7c55ae571555a2a075558246a05580c955556ff8b7556df8d2554397535532f47f55241fa454fcb94b54f3f7a354dfc56454a4af5d549dbd175483fc3e547061935460e8b7545da673545752d95455023f5453a178543c25c1541756e554070b6753fc29cd53f5799353e31fd353d1407f53c6b54453b7b160538c3adb5387a1d753767504535a8c1f52dc314052d554d852ca797952c96fc752b15e9c52af4c6152aa118b529ced27529ada1452288db051da52c451ca40695113558c50fc70ea50bb575250acac40509d89175091a7cd508c248250524d50503fa7424ff25d8b4fe91c144fcb7de04fc32956
  | 6, 14 => 0x5b5b18b55b4f80425b3c64285b38b71b5b3710ea5b348e6f5b16d7eb5b05aeb95aff5cf45af7e3535ae23bcb5ac8c95f5abcf3e15aaf8fe05a8c2bac5a49fa625a09fbfb598508f1597a6273597745835959fbf95958a1c15912750359010a0a5900d0c558f9fee058f816ee58b3d62458b05ef958aca54058818b0d58771c2f5861135958607cba585976c0584244665833dc5b58272b3458170ac157f2974857efe34557e61d4357e5053057b66df357a8c74d57a800f857a065a5578c603c578aea255782347d57739fe057733f935763efb05760c457573913f756f5181f56f48d2756d3635a56c9ebf1566674a3565a8670562b1af85623313e5619e38e
  | 6, 15 => 0x60a3cba3609c853e60913a9b608dc3706086bd76604338f9604334d86026d5da5ffd47f85ff763025fe6e6e45fb830db5f9de47a5f8491825f3b19fb5f32d0da5f207ad45f194e8e5f10b2e15ef5c91f5ef3bf015e850c2e5e5e49815e5a88ea5e39395d5e1214ab5e09a81d5dee83095ddc3dc15dbd96515dae100b5da8ce8b5d92e2f35d8b84175d854b205d83e51d5d7c34345d747a785d498c765cbe457c5cb65ad25cb211445cb119c15c8e8f155c8aed295c877c615c79cf6f5c625a425c54592b5c518a525c4c516c5c4a3a495c1f20165c1755435c1066895bf3f2be5be879b25bdeb5865bdafa475bc3886e5ba3bbba5ba028a85b8fce7e5b5c249a
  | 6, 16 => 0x6768cb3267542b2d674dc18a674c6b7c6741099567243b1367219c70670ace4066f5c98966eeaf1866c4266566c37efb66ac3273669f01fa665f90e9664ca8b2662cdfd16629bd6166212f096613654065fe5af165fc78d765be29dd65b2cf0965b12bd3657ecc5b656149946552e6ac652630fb6512df5564d33bad649f67446497258e647f185d64728d6b6468bc786467c4b1643bcb12643589ab6429b5e3640f0f6763ffc1c263fe37b963fd8493639c1099638a0c1f634917dd634254ed63149c1e6304566562fe4fc8629aac9e62915d7862630fda6228ab0d61d226a7617c58f8616a953361572b80611226aa60e1a5e860df8e6f60d17c1e60a4febf
  | 6, 17 => 0x6cb8d3a66cb81a816c6911c86c5403266c512b576c4cb2376c3c69696c2814d66c2538466c1bc1516bf371d96bf35fce6be2e9026be1bca96bca2ef06bc496fe6ba2a17c6b8547cd6b849b0a6b7cec296b6a5fa76b4bdbc06b4aab856b4843956b2d61ab6af6a4fb6af01f846acb8ac86acb8a7f6abe74976abdef546a9c2ee36a8d42056a8be7206a51b0296a37bd9e6a11d46469f200b369c7776269c6a9f269a34aa6698be1a8697cb30c69753411696f3e3b69361a1c69124e03690f67a568df5aee68bd3f06688e742368759f9c684a886f682cfb886813567f680ad75367d2b18067cd6ed167cac91067c775f567b1d83867af9bf8677dc570677cf43a
  | 6, 18 => 0x73a8733e73a5484873805da673774c1c735d5bff734bf9ab72ef7b3772edcb5e72cddf6d729d2ecd72852c5d7266b21e724162bd72411665722cd1ce71f6c46271e1419571cc7133719c84f1719b3353719924807167d63b716255aa71579b50713e2e747134d31f712d90c9710801c870be075c70b0f4007083391870565af17045ed7870381e09702733177026a4b66ff80fc66fdce2ae6fc495596fc353656fc02e7d6f9cb6ba6f8ddf8f6f8171e36f4ee3266eef96c16edf22116ed965846eb6c8926ea9b2aa6e889acc6e5a26876dfdbc156dfce96c6ddefcc36d8e904a6d828dc86d7381076d36cfc46d2b11b26d06f39c6cee0d7a6ce020e06cd9f4b0
  | 6, 19 => 0x799036bf796f9388796b07bf794e7baa79284dd6792525a2792521a07919ef3379155d79791115b97907413278cea3c078c106e578b5735178490957782eb4f777fae6e477ed753377d9f84377c0b9cb77c0a98777b94d2e776b4406773843f9770e328a76c9181876c53cef76c17a0076baf87b76a81a8c76a1bfcb7689d415767fc3f97654268e7620d9db75e12d5a75dcd57775d5b2e975cd8f66759acf55758da93e758982137559a90e7540f246753efa30752ae40b751b54307513a54f74fb13cc74f4d88e74ec26ee74bf80bf74948f0574788f7974740ab474661b6e7446ee65744376e47439b3117436c2fc7424155a7420b88f7400abab73f775a6
  | 6, 20 => 0x7f3856a27f380d357ef283a57ea065497e770f837e6069557e5cf1047e27685f7e083e747e07ade57df748e37df55b907dd631057dcd05237dc4a2bb7dba2d867d9d12d47d95eb8a7d94ab407d946e607d9243507d71f8a17d6999657d62a7a17d47fb5d7d3570c47d138be97d052d467d00c8167cf4cfdc7cb1d1a97ca1516a7c9cfee07c8fff5c7c382e607bf135607be287747bde9db27ba492d27b809c877b7c538c7b506fd77b34c34d7b3398b47b0c15be7b03a3597ad601e67abdbfc77aa4d2617a68e2b57a4229387a3e80007a38fd137a240b187a2360f27a134c4a7a0b477f79d9af8079b2caed79b0646179afeae179ae7bca79aaad77799e4f32
  | 6, 21 => 0x84c5bcaa84b147d0848b16208472cb3984666515846430108463ee5684319e29842b41508429cb8f83ff3c1183d75e8a83c2805583b4136c83ac55658392e91e8383750b837afb3883620a03835da4d38355cf38834db686834534f08303489c82faf3bb82f0feb882edeb8d82ed9a3b82cc691e82bcaec5827c4e3682582df8823f9d0e823d00e0823c89e3823124e482168d29820e9514820ddd3c8204658181a9e0d3819f9d75817b0ff2816493d98151f4be8143d521812df404812a60d681205ee9810252a1809d8221808f1b5b8076500d8072afbf805539b380538a1c8033764a80183b377ffebd7f7feb15de7fe6bc2b7fdeafba7f77f8b57f5a0d1a
  | 6, 22 => 0x89bd03a789b67c0989aa9343899e08708998aea9897f3b74897d8e16897a4e87895b3aba8951a0f8893cd5f88926020a891b8d208908a9ed8905058a88ebe56b88e70e4288d6e53088d3d3d088bbf40f886df9358819672d88036d4d87fbc70c87f06ab187d61d2887d1552287a2f95b87a06395876dd910876a569f876553eb875da50a8752edfc870a39e186ff062b86cfcaf886bdb5c986b8da3f86b00c5086a8822d8643b1ad86366ef0862adb21862573568622a24686085943860377bb8602c54d85ec493485e0b8c285de377985d596eb85a0bd7085925003858808b5855cdd6b8556609f854ab1318538528585309337852d914d852c5cd384de057c
  | 6, 23 => 0x8f7fe8de8f7bc15d8f400fe18f3ecf978f27155b8f21860d8ed9ff178ed5ab748ec873288ec841908ebfa1028eb83af98e97a4ff8e7b60388e5821d78e4448b98e31abb18e289d6d8e083f988de9aeeb8d9b51e78d8a24218d7de1dc8d7d986f8d5be2e88d40dfab8d1f09698d08c88f8cf5ae908ceadf398cca56bc8c9ecd288c837c678c322c8f8c14c4578c12e91f8c0fe4ea8befc70b8bed52b38bead2528be4cc038bd521648bb319d68b8e425e8b84ab8c8b7f11f58b68dee98b3a5b168b2cae578b2b1afd8ad58a968a9f60008a98a88b8a78483a8a6ce3c48a37eba78a343b478a2872cb8a2530878a0aa9428a05310a89cc57f089c4d8be89bfcbbf
  | 6, 24 => 0x963d6fc29635864e962f285e960f4703960b4c0295f5831195efd11f95e4b40f95dc025b95ca1d7d9595f006958f34ab955bc982954fc74a951dbef2951d273f951aef4894fd2eef94d83cf594cbfddb94bd933894770ba0946a4f0c942401e093df078393a268a59373ddc8934b6f319348d1f693412b549300dc9c92f47a5292f15f3392e468d192d223049255b9819252773d923307279213db809209cee691cbeb6091aad4cc91917af89185cfda918396a7916febaf916dcdb6915af28d91562de89146b2d491356300909c2ce9907824a99076f290904fc08c904a588f904144bb903fdc74900a2c4e9001bed48fec74a18fdfff228fcd28168fc438e8
  | 6, 25 => 0x9b78b5e79b77b64a9b5ae3819b3e4af69ade7bad9ad726249abbc7df9a8494db9a4122369a1fd6439a1839aa99b19e5c99a54ddc9993434899897723998839439972f240996760a899454893993dc5af993dae579901af0398ff27d998e8429298e4730398e0a5f998c5d9dc98bb756b98a4096e98a08e68987d76e1986dfe05986b3908986abbc1985258fe984f1d96983672419807e41598028ee197cb8c3497c4c6ae979a744397742999976ccf739750f7ba974eccc397348d9e97233ca8970fbc6596f7657696ece7b896e8a2e296dddf5c96bc75a696b8154096b24a3196ac916196aa607796a8a6ee96a6f38c9695b876967b9de4965974d79653a0bb
  | 6, 26 => 0xa11f9084a11cf321a10d4086a0f9272fa0ebc566a0a7e811a0980277a0977373a0802b4ca063b8f7a05966baa0523f53a03f6014a02712c29feb4a129faef6e69fa22b259fa0f1b69fa07dc79f74bc289f4bceb49f48979b9f44321b9f1c01d19eab59139e723cc89e70058f9e570fb09e337dd69e25bdfa9e22fce49e20c7299e184a1e9e1212839e112c7e9e0de6089de6a8149dc57b0a9d86dd349d845ad19d823e5f9d6711479d4d8f379d3d8a0b9d35794b9d27d37d9d1f8a519d0893a99d0583ab9d052c3c9ce595d49cc5f8c49cc0eb729cb109e29c6e28a79c2757e19c1561f39c06557a9bfcf8939bdd201e9bc529e79bb53fb49bb01c539b9f5d67
  | 6, 27 => 0xa7db9f2ca7be4e76a7ba3eb9a7a8cba9a7996183a76c880aa750faada7402bfda73cde84a721b16ca7116bb3a70b6516a6f535a7a6ded06ca6b44ec7a6a73267a6a05f70a67f075fa63b2cbea63606d4a6359a24a628c57ba5e0a217a5b6dbd2a5ac23bda5a745dfa59e4e2ea58c2fe5a541ae18a535da5fa50bd1d3a5047a27a5011d12a4fceec8a4fcdd8ea4f27bcda4d65e63a4c2fa4ba4b97d01a4a69abaa44d6ddca4470ef7a426fadaa3f32bbba3ae2370a3a686d7a39daec0a37fac28a31dc82fa314574ea2f61766a2e3e7eca2db35a4a2458060a2209275a21727d1a20e3af7a1c5cbafa1a0e504a19c4417a190fa6ba16fb845a16c3686a145a79a
  | 6, 28 => 0xaea94431ae9a5753ae962dd4ae71579cae6c860dae5be862ae1b8f93ae09cb05ae06b7daade6da1dadb9769badaff352ad9546d3ad54fc4facf24c17ac635487ac579dbdac544190ac515e29ac29d0b5ac22d016ac2116deac1e24faac054cbfabf98d2dabb64e6eaba3532aab64cf30ab52b9b8ab4e1ee3ab087c5aaaf71750aa652c20aa5c1919aa3fc014aa3b81adaa0e7879aa0b703fa9d5dcb6a9d2c0eaa9c444e4a9be4121a99b0e4da9898bfaa972ee50a95f24c2a94e5e70a93b3f04a91e7c5ba90e732da8e2a209a8cec452a8c52d0da8b42ac1a8ad7202a87f8609a851f849a835d8cba81638a2a8076183a7fccd0ea7f69f3da7eccc30a7dc3d9c
  | 6, 29 => 0xb4883016b46e2fdeb46a9230b467ada8b45302c6b44752ddb4405875b43b004eb3fe7b55b3f1b938b3b63641b3870fc6b37fd439b317d927b31467edb30d0307b2fcac0fb2f51681b2f0e72bb2d295fab2ca0451b2c8046cb2c79b01b2bbf311b2b25d85b2a397e8b2895fcfb2219bddb2213450b22053b9b203236cb1effcbeb1ec1211b1e05bb8b1c677f9b1baf451b1b6d2b0b19ba598b191b352b17ce0a2b1717a88b11c7d80b0c610c4b0c004ebb091542eb0762716b05ee0eeb03e10b0b01c22f7b018361bb0165ac6afeb952cafcced50af8789c6af7a2840af76c5faaf6d72b3af6a03ddaf4b47d0af4a9b6faf25881faf2020e7aeb5846baeac72a8
  | 6, 30 => 0xbae9bc66badfa43bbace8f4ebacb6a6dbab2167bbaa0503aba5c6786ba4c0f55ba427769ba409ef8ba37939ab9f6c2c1b9f2cb64b9d5aae3b9c6c625b9af7d0fb98aedf5b98a0a69b9844959b97d6167b97870ddb94e0794b8e1de6fb8dbdfccb8a1a453b87f2c70b87913a6b859688eb85403b3b853fe54b84c57c0b7e63746b79f8e82b792fcc1b784616ab751b9acb728ef04b6f09a75b6d03a33b6c3748ab6b996e1b6a80914b673c76cb65ac316b656a56fb654935ab643b512b63711bbb626eda6b625d094b61a46d1b603d9b0b5b83f51b5858d0fb57393a5b56b9880b5401721b53f10cab52dd36db5234b8ab4f8220bb4e52d70b4caa61db4bdf235
  | 6, 31 => 0xc0bda2e7c0baa583c0afad7bc085ecb8c0734fb0c06fb187c0698e1bc066cd23c02b3da5c0294b54c01c0cb1bfe9a7acbfe19f1cbfccd538bfbf3c6ebfb4c5a3bfb1a820bf914e4bbf7f0062bf67b4dfbf22d41bbecbe1cebec4a0cdbeaa22a9be9b5de4be921818be7f693ebe7e781cbe5d603ebe3b8e9bbe3adb75be312066be2b87b8be1bda79bde62241bdcf9cdcbdcaf761bdc60a32bdb0e0cfbd9cb973bd164f64bd0935ffbd0703b0bcde0249bcdbb90ebcc06647bcbc36e3bcaa8a54bca7e6cfbca4ed06bc389059bc26c126bc24632fbc23a41dbc15134cbc09ac58bc07cbc0bbd0492fbb9986d2bb9344f7bb84c236bb5d311fbb38585cbaf63e73
  | 6, 32 => 0xc622c890c61f138bc61d720cc6197f3cc608b07dc5f350e8c5e6a6bcc5d05ce5c5bad5c6c56fa4d7c5626eb0c555a841c547bec6c53d8c08c53bb67fc53ba72cc5245a88c4ffdb04c4eb5f49c4e97d99c4e010bdc4d7d10ac4c485b8c4bb4c6fc4ab0150c49c30a9c49b647ac49b152fc46a5374c4695477c4152159c3e3d1c7c3de63e9c3da31d1c3cd08a0c3c9388ac3c6cd88c3ac951dc39af751c3943823c38d12cec323efd3c31f4212c31a444ac2c6cc47c2bf8b37c2aff8f4c2a7d97cc238e1ddc2125477c1fab0e7c1f89051c1f40cdbc1c0c5b5c1b96db9c1b7511fc1b25c66c18affa1c16fcc02c133206bc13068fdc0f6d01fc0e26b05c0dab955
  | 6, 33 => 0xcbfdd192cbdb7403cbd8d633cbce4914cb7f9debcb60034acb56f506cb17515ecaecd1edcabf1ae0caafa204caac5fc0caa52767ca91e8bfca851d4cca689152ca46faf8ca3be544ca3bd1dbca1b0129ca066aadc9bf24a8c987905fc97314a4c96d1838c942ed50c93e3c83c92416d5c91c67f4c917ea96c8f208cfc8e1bb57c8df5367c8bc95dac881a544c86e5060c849636fc83a2353c838569ec818afc8c80c515fc80b7e56c80708a5c7cf95a3c7aa8e47c790afb3c7881086c762af4ec756fa31c7502f59c7373b89c72fb166c726c5e4c7225babc71db7fcc719b403c714a5d8c707f1f0c6faaf89c6f1e783c6d76fccc6cae0e6c6487b10c62d303c
  | 6, 34 => 0xd10d8e35d10d5f1cd104d134d0ff53e2d0fd9281d0d89fb3d0d32e10d0c68a84d0a75ff9d0a61bdcd098c201d08351f3d0676a09d0515167d033d695cffcdc59cff954f6cff45cc6cfe76057cfd82637cfd813ffcfc5fed0cf8a4c08cf785167cf75f437cf73437fcf612e50cf4d643bcf4cbd80cf46d03bcf0cd2a7cef53eedcef046adcec1e1d5ceb30203ceafcca6cea30211ce8b0a95ce7ebe67ce6d856ace51b5a5ce4d370dce49f4c9ce46da03ce449156ce3e9c92ce1639f0ce0c8c3ece05f241cddd44b2cdc2df21cdbdb488cda730dacd8a7836cd6708c2cd5ba52bcd0c5e05ccfc1636cce0e91eccb19334cc6a28b0cc2d8388cc1faa9ecc10829b
  | 6, 35 => 0xd6773b7fd6413f02d6298af2d628af5ad6287913d6169a2bd607519ed5db7fd0d5c7386bd5c4ba72d5a4bc6cd5944f78d57e704ed5710815d56637fdd5634336d55f4066d557b959d52d886ad5199fced51358c8d510cc02d50253d8d4fbed3fd4ebf4d8d4ceccd8d460b7d4d45fdb92d45db04cd45cd5dad44058ddd439ec08d42323b2d420e3e7d4150415d40006c2d3d29e6ad3ae3228d3843bbcd37cf448d37ae575d3449814d324b910d2ee26d2d2d9a676d2d26e1dd2cfec73d2ce0e4cd2c4479fd2ad1fe8d29fc851d2753d60d2692bfad25fc212d257008bd24f51aad24569e3d2161616d20ac5e0d192e7add17462e7d1577f64d13f8310d1280ee2
  | 6, 36 => 0xdcf9a1bfdcf65f7bdcf557e0dcf4c96cdcf34483dcbcbfbbdc9f80bcdc8d77f3dc506a68dc4d143edc3ce2dcdc0d5098dbffe520dbed0874dbeb5971dbe23665dbdb78dedbab5d1bdba88018dba82c2bdb97fcc7db8c6b62db7d65e5db657eb1db61b97fdb48d195db414ac4dacc043bda548d51da435cccda339dc6d9f8bd70d9f4505dd9df6eb4d99c8040d98a0933d96c5b66d95cdc98d9568233d9530fb2d94d0915d9460a48d93aa5d2d8fe9e6cd8fe96dbd8eb9d66d8ce2a51d8caa886d8bda17ad8a89942d892482ad8637ef7d83127b8d7ee046ed7cf6d80d7ac6e6bd7a900cdd792bb5dd77a0436d73a195dd714e24cd70574bbd6ef288bd6927b3b
  | 6, 37 => 0xe23e5c81e232d1c0e22c607ce211023de1f8f26de1f3bd62e1f189e4e1e8a0f2e1d91e2ae1ccd6d3e190cff6e15947abe14c8f2ce14790c3e13447bae12f174ae0f2ab22e0eb83bbe0dc44c2e0cc0659e0c0e9fbe0bbb7dee0ac1501e0a6e0ede0a36057e053340ae030e0aee020d30ae01420bddff03505dfe0dc58dfc05e47dfa9d700df9bb28ddf833448df679c9adf5b8dc7df1ea0d6def4de06dec8dd2ddeb7424edeaec489deaa2c1dde9ad4b5de9941bcde55f610de348b6fde2ceb91de1cd909de0051b8ddfd62dfddb8521add8fc2e2dd8f6551dd8c871cdd60eb97dd5822a9dd5423e4dd53887add525de1dd3e05addd38391bdd15581edd091a9b
  | 6, 38 => 0xe97dd4b4e958284ee9475e4de93ed79de919ed6ee918ca71e9118f75e8eb3cb1e8d00f99e8b56b6be8457dafe8115f8ce7edacb3e7ea8010e7cb4b19e7bb38bee7a96be9e7827e65e766722be7661fcbe74be78ce7146a29e6fa31cce6dc0b3fe6bd360de6995140e67a08b8e669969de6676291e661d225e6574a84e6506356e6504001e645f105e62aa995e61c9e25e6135f1ee610f9a2e608eb82e5a9c9c7e523a631e4de95fbe4ae2a13e43e36b0e432f9a3e42db610e42c2181e41ed0a4e3edaf13e3dbdd98e3a302b8e39f6915e37e9b33e36e6beae36264dde35d8355e358e402e3246524e30a93e1e2f94af1e2cf7141e2b06c39e260e47ce25ccc7c
  | 6, 39 => 0xf072c465f02e2c2cf02704c5f012620df00f0d44eff74a55efd9c29defb05913ef5a7e21ef1d5d0def0a9c04eef2025feeb8b239eea369e0ee9ef83dee9713f9ee750a47ee7337bbee49e4dbee333cbbee305f10ee075b1fedcc9347ed698ceeed6437e8ed4d574ced0bdcb1ecefb757ecc9bbcdec945826ec42ee19ec402c8fec224d2aec1adc03ec124693ec06e3c7eba699b3eba676d1eb9faf35eb9f4f6aeb9708d0eb8fab93eb8ec6e2eb8a179deb878de8eb739b84eb60b339eb024af5ea9e08e1ea9aeb45ea95a7b2ea6291c7ea512d9dea4fba2aea3e48f3ea269b0ee9fcc277e9fa1d89e9edb765e9e52e42e9ce2e8de9c68183e9c0510ee9a8a9b5
  | 6, 40 => 0xf6ddd4a8f6dc9948f6d3c3c1f68c3fb3f6891439f67e0070f677b5cbf6062c82f5fac2def5d4d24af5c8099ff5ac6498f5aa9f47f5a92930f57b493ef5744e06f51a4ecaf4fbf238f4eedce1f4e82afcf4cff08bf4ae67abf4ab0cc4f4a915dcf49a530af47d9263f461457cf44f93e0f44f7aa9f44822b9f446f352f42ca7bff42680f8f416d68ef39f0860f383db48f379b7baf37132a9f365579cf354282df32f618bf322a839f322a437f2baf216f27ae069f2717246f20aceb7f2015edef1f0aaeff1ef7f8af1ebed43f1e63184f1e3ad33f1dc9d60f1c9d71cf1a25c21f17ac392f14d1ceff146d474f105962af0e34177f0ccadb9f0cb8ff5f0848a55
  | 6, 41 => 0xfc01fc3cfbdaf30bfbcfd930fbc3e5d0fbb18e4efb99e3d5fb929e52fb8a11d5fb7cd561fb6b3818fb69e634fb63ed29fb49219dfb37e22dfb0f75cefaff6b26fae6c8c2fad9e360facb110cfac6ac2ffaaff180faa79ad1fa8f7d6afa79fa9dfa67d864fa629f43fa5035fbfa4df55efa4cf9fdfa483469fa40e678fa33c36bfa1933f9f9d66c4ff9c9b485f9c5549ff99d597df997532df9677f7bf94d2c6ff93ae8bbf906e46df8954564f88f178bf887e36ef86aae08f85d5ed9f8544b7bf826bdbbf812dd0cf80b90a3f7eb36cef7e59e44f7d8e8e5f7cc09e0f7c23afbf78ce987f7665bf7f760c2def74823d5f72fb610f6ff7fe7f6f995def6e17f55
  | 6, 42 => 0xffb7a247ffaf8485ff72f83bff5b7c5dff4b13b0ff228d1dff09dffeff034658fef96de2fecc9ae3fec4ec02feab4726fe84a9ecfe7dbbcdfe697cd4fe36d516fe24fcc1fdd9ab4efda9f5a5fda1a749fd3ca476fd31b98dfce8f51afcdfa76dfccec7c2
  | 7, 0 => 0x1d26e0d21d0bb3ba1c8c6d131bd883b61bb76bd81a35c4a819898e1c19756bba18e4d82f18d1728818c9ab171825760717e3da93175bcd9e1720d1bf16cbddfb167dd838160fcc4615f49f2e15aafbc6158fceae14f99a1c14de6d0414b23fdf14abc546141d8024140214ae13cdd306137fdc2e12a80b8811a15e7711722359115886ef11517b4b114bc4d20ffda3820fdb77810f4215a10f1082c50dff79080db58e820d066b980ca19b180bf0396e0ba2fd160b40e5b709bd6021097b2278097385df084d284806fa6a96069e79f60639a9760628cfec058fe465058847cc057ad9f905616d1d0447b54c03eda5ec0349ac300301517902ef017b0144182d
  | 7, 1 => 0x399bc38338551ee1384fac783815205b380f406737ba67653752c90a37397a4e36e414cd36b08dcd369b90633602a4dc35fb084335067a05349424f7342dd78033ec86d533e95c0133214405321432e131b9e72c315a125c315275c3312d15c83111e8b030d6ffe23059e93d30521c543029c4c72ffa94c52f9f757d2f3d66202ece6e812eaeba5f2e016b932db05b7e2d7d106b2d183feb2ca0dbd52c66de412c4a52472ba0e59d2ac1145c29116a5128b930c12835f8ce282fd1562823b51a27f7ce2326e19bf926cd203e264c14692616333a242e517f241a322623a286aa2314e16022bc7a4a21c3601121bbc378212ac2e4201c9c6a1f1124c81db20a24
  | 7, 2 => 0x5580c95555659c3d54bf01675494817d53e95e6253e31fd3539d73c7532edde4530390905224739151eabfb351d3815550d3c35450cb257850ae33c7502e92735014fdb04fd121974f45f8dd4e9c2b0e4e7a1c6b4d8837c64d81105f4cf6d8ee4caa10e14c7768a74b8a6aaa4b82ce114b0f749449b9123c49ad0c0e499cf9b349692ff5494c888f48f8b064489a59ed47971c9c460f770545812a0a456c5a9345512d7b44ecac6d443e8d7143aa6ef042be05b742b403ca41596a6a40c3c81340a89afb4058deb63ff40e363f42ac8c3f144ed93eeadb903e98d2273e8882fa3d6e2c573d3837b33c62f9e53c4a71d63b576e793afeaca03aad94143aac697b
  | 7, 3 => 0x759fbe6d756727aa7436c2fc74126c6673774c1c737400997353b39b726164867234d19e71ef27c971d89de471bd70cc7047c66a6fb56d036eef96c16d6cc8776d0c0ef76cee0d7a6ccdcd166bf371d96bca2ef06b2fc32c6b0cda836a6fe81768f4ceb268cf3d3667cac91067af9bf8676f700467219c7066c97f4065d0755f643bcb12641f6b81638da07f638866ec637a6c02626ee82d62674b94624070e56199633c60e5074d60d0de43603106125fb830db5ec168625cd99eb85c83587a5ba028a85b7628385af420615ad8f3495a6022245929e4ca58da824558bf552d58a11c4f58808c99585976c0583c4bcf58310c38578aea2555ae571555ae3e4a
  | 7, 4 => 0x946612fe93eaa56c934b6f319252773d9213db80920c23b3915af28d907824a990253ae58f977ff88f6d2d8d8ebfa1028eb098a68e7b60388db76d598d9cd6c78d4355498bf6bb2a8a37eba78a2872cb8a25308789f567b6897d8e168945e20989202c7387fdaa9c86db63a786b488f8869b2c72855cdd6b853d32d184db3f7784546d54843d23988387b1bc8355181c826826e8823f9d0e8203566881607a198151f4be81454d018112a54380538a1c7ffebd7f7fec20777fa40e6c7f380d357ec1478a7df55b907dd631057c7d61477c62342f7c1933297b86ccb67b0c15be7b00d6f17a58c20d7a2ae7427a0fba2a794e7baa78fd1a207857196b7855a138
  | 7, 5 => 0xb317d927b2fcac0fb1c4b535b0b497b9afeb952cae962dd4ae223ad8adb9fa1cad1d1118ad1c22b5ad01e400acaba055ac3f49b5ab087c5aab05233caa5c1919aa0e7879a892be35a86fb020a8640d78a848e060a82e3c32a7be4e76a67bfd7ba58c2fe5a53a3b43a530e5ada4f920a9a4ddf391a426fadaa413b06aa3a686d7a38c974ea2db35a4a20e3af7a145a79a9fa9b1759e22fce49dfb7ec59db35b619dabbec89d85706a9c21b0549befbffb9bc5e5059adb565a9a099c709929642998cdbe3e98cbe07998c5d9dc983672419812195e97945ce79774e46f9727f45997097d9296c12d4b964cb5f7963188df9587ce599560f3aa94d83cf594891ce4
  | 7, 6 => 0xd7c2ee4fd7662388d628af5ad5fa3812d4bc95c9d4ab1eebd491179fd4683e24d42c471fd42323b2d3975d0cd3887c6dd37ae575d1e789e0d182b960d0d157b6cfc0bdb8cf924670cf423319cf0cd2a7ced404c9cec1e1d5cea5639bcdb0a6fccd6708c2ccafed12cc33711ecb56f506ca851d4cca55b684c9c5acbcc8a932b8c8a5e75ac70858adc6174aa0c48a553dc400a038c3f1ca22c2e989f0c2ce5cd8c1d923f7c13068fdbfeb6912bf0eb150bd1a7810bcaa8a54bc6664cebbacd8dab9e02942b9c6c625b942854cb8b5244fb83c4765b7f960b1b79f8e82b784616ab7640795b751b9acb73e4428b6522288b623ab40b4931f91b469ededb37837a0
  | 7, 7 => 0xfae0e8cefaa79ad1fa629f43fa5f37d6fa30de8bf763b84bf75095aff6ff7fe7f6af1dfef6a54d38f69f542df670dce5f446f352f3adac55f365579cf34f8eabf1ebed43f14d5bc6f146d474f004eaafefae6121eea369e0ed2fdec6ed04d362eccb0e46ec8120f5ec4c3155ec224d2aec19ac9ceb7fc965ea6291c7ea4fba2aea312f18e9dd8801e96d180ee78a70b2e7827e65e772f5bbe6bc1dcde69c076fe645f105e6208924e412e5d9e35d8355e35cd0e7e34b7d3be34654cee2e6acbbe2354b11e1ccd6d3e1c070afdf3c9290df1b7ab2df0398c0dee86ba8de30f886dc466ec9dbe19e49db51547ddb303c9fdaf71e6eda56ce15d8fe9e6cd8de0600
  | 7, 8 => 0xff78601fff45136cfe68c6bdfd811e5cfc9b85adfc1c99c2fb710033fb6b3818fb1f86a4
  | 8, 0 => 0xec19ac9ce2354b11db303c9fd0d157b62c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4881c402000002840c00220310000410c9201002081c4020000000014000007081800180a20000000000020002018804008205100803240220100649024020100324800000c051008032441201000301c4000000000018010a649000010006200000018020600121048040000030810000000003008219240000c432480000000108100048c9201000001420400002144080000000014132481301
  | 1 => 0x6499040000c9038800000c071008000806200006298840000c900880002084090000344842000000080206010532480001920310000104c92010080192402005003880000000000200244c4200006480c40200c902880001a005100800080a20100001922020050008800000000000000280e200000101c40200c9214800012207100000280e201000000c20600d00288000000620818000085103
  | 2 => 0x6400c400000203880001a2209008021040200000018820000852108000022071008034041201006481440200c5038804000064081803040a201004801c4000105324804019260900802040a201006081c402001232480001020710080324c8201002019240000c8018804000007080801000a200006419240000400388000188051000020406201006488040000c4038800000064880003140a201
  | 3 => 0x1420000c1300804012260100803040a200006408240200c80088040200429008031441201004288040000c1038800010864900003140220100641924020050028800008240900803240e201008099240200c931080001a003100000000e100006080c4000084038800000001081800080a200006080c402010132480001200710080420c5200000008220200002044080102649008000006100
  | 4 => 0x680044020090104804000042880801040a2000000014208004103880000a2401008010402201004080c400008500880000004088000000c5101000019020000003044000100071008000085100000019020200513008040100031008032485201000000420000000184040102401008000002101000010a20800003144000000608808000081101000001420200002104000000200800031402200
  | 5 => 0x4800c40000c8008800002207100002140a201004281c40200900088040192209000021406200006401c4000081028800008264100802040e20000080144020041304804018a0310000324c1200006080440200510388040192601008014002201008018a4000000018410010a209008034480201000801c4020100214800018a201000021402201000008220000c93148000000010820020402201
  | 6 => 0x300404000040080803000a201006408040000c0038804010a05100001440e200004281c40000c0018804019240900003140a200006281c400009110480401900710080324c5201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 39 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20805070102000a03090900080706050403020100
  | 5, 0 => 0x10716090502150114050802021312070e110702100f0e0d030c020b09010109
  | 5, 1 => 0x719180e1d0a11051c101b1a0f0119020105020404150312010119030e180f17
  | 5, 2 => 0x213031527130907260225040118050524231a22050209202108201a121f1e09
  | 5, 3 => 0x2c302f0717022e090a09022d0301172c2b031c012501171b022a01292728030f
  | 5, 4 => 0x3172d1d17053605193503300e1a0309073334011a0202332201013231021701
  | 5, 5 => 0x7301b0101020909012419012d023b1d3a0101392d1a0b011313380819023701
  | 5, 6 => 0xf1a4140032d231a3f040302033e083d020520051a0733171c3c200202010202
  | 5, 7 => 0x134518232e35200944010302092e220331432003140229011b2e423001200201
  | 5, 8 => 0x463e17010935013331084b094a0103090149080548013347092d024601040115
  | 5, 9 => 0x502020c3301020102014d1705041916241d28041d09050102012e4c02354823
  | 5, 10 => 0x56033755540220010135530152402051032a50032d1c0205014b02023c014f4e
  | 5, 11 => 0xf0101200301093a170209011b5503011b1c274301570214200e023109134e29
  | 5, 12 => 0x2901311b09031405180934581a1e0450172815090515072c0402090e05022b1c
  | 5, 13 => 0x1b050e115903032401152709210c1101130e030513015208090801030130024e
  | 5, 14 => 0x29161e155a032d2a290902091c011a341903170e0346031a1908170308010322
  | 5, 15 => 0x230e0302303a5d0208043d1802090a0a5c202426095b482909021014213a0114
  | 5, 16 => 0x31a27096002032f07050141015f015e02310220084e0e593a0201340123051a
  | 5, 17 => 0x2a02030217024e03081802020802620a010505276223330205081b610e330a02
  | 5, 18 => 0x103024c433323092934081e340e010a2043010f1f03131d050f1e1917120901
  | 5, 19 => 0x5e631e350801570201022303032201033b285105012f053d040f220c26011402
  | 5, 20 => 0x1b0207011b01620222651b09090101312319036414080929352f02112018072d
  | 5, 21 => 0x1935081c020b0515051331011307031502661d01311f19022803052d1c0b351b
  | 5, 22 => 0xc210101010e1734103f21351a1c1a2124124c0102020e1a2809010a13290224
  | 5, 23 => 0x21026608140f506702010801022d14030129070833200203293f1a57055a2d03
  | 5, 24 => 0x2314c1c6857070943090518010801030e0f620702172807270720033f340309
  | 5, 25 => 0x4011a030327010131570102050302056a080803200209692d64291722051d18
  | 5, 26 => 0x1f3549266c332f5e010203023c4e0424274e03031c046b020a543113020e0d07
  | 5, 27 => 0x4e04172d6808020909011d62024e291a211b0e0f02033533126f331b346e6d01
  | 5, 28 => 0x12021e0e526770694301053501623320332f0e171a1c33011818432361031535
  | 5, 29 => 0x294f080f021701176962021b0e17175116031457050213464f03053d43051b01
  | 5, 30 => 0x301101424575a020202011d0e331922712c3302022f385a034e4d0501014c1d
  | 5, 31 => 0x460705023d070813010509161c2407310130293c3135540e22440105014d1002
  | 5, 32 => 0x1a35011a021c620e010271023b4d02020357012901170908340f01013d081001
  | 5, 33 => 0x62020803332d0e02096f250109082f01023b4b020e15050202721a081f100118
  | 5, 34 => 0x570e3c02620c01022327082103011c0e2a280e2e0a2202011207032c05701003
  | 5, 35 => 0x12c011a200e012a0262212d4d0233383b38281e0307572f02090a245a600226
  | 5, 36 => 0x351423772202021f0271231401500d13760f70157517011a1974072273210e02
  | 5, 37 => 0x3f053505023702093701236303540101021801020820020170022d48571f0e0e
  | 5, 38 => 0x2e192f02010c0235270f330221094e550835142d120e1d2e2d5203151b050205
  | 5, 39 => 0x48340703090803790102780e740212011a630117620546020202120c01334d02
  | 5, 40 => 0x80437572919011a24173d02094c027a4e021b26371d514c17021c2908342034
  | 5, 41 => 0x62030137070308132d02023a021b090f1a31240f02341a3d01555760020a1537
  | 5, 42 => 0x68645e026224193508091c021607230201556835233378275e0e070001080262
  | 5, 43 => 0x83f2f170e0e023c020101190124290507176f7c0c64023e07047b0108012c24
  | 5, 44 => 0x10102022c0e0e11350262081607512e6f694c2c01236c7703011929332d020a
  | 5, 45 => 0x1480710150e021301315223030a3d2d094c021e351e034610040818031b013a
  | 5, 46 => 0xa170122242701540c113d0357201a08170903
  | 6, 0 => 0x822b013e082001433d490801810101807f081a7e087d2b072249742b01017d37
  | 6, 1 => 0x1b826d871749018608291a4985830101851d01847c080301171360310883172b
  | 6, 2 => 0x18b6346088a012b6c3137088988010231841101838560081a2b840117621a1b
  | 6, 3 => 0x80101088d096c63081a7e018c02630f49297d08080115156320834908018888
  | 6, 4 => 0x10160600163608e08221e8302842c2b418a41178a7f08177f010e8a01031a2d
  | 6, 5 => 0x847e018a01082b17027d02086324011a166c8801019001293c0a498f13691883
  | 6, 6 => 0x31010117881a83862d904e4101018b3d0149082b858a172b630578856c028403
  | 6, 7 => 0x836008198e0149019288491149085b83082d626009314929013c319117220129
  | 6, 8 => 0x4324608830886329011a01018b0a4e7f011a138b8a0194938a01016c14016902
  | 6, 9 => 0x29084907837f6396026c0123490108086c01952b012b051a83835b018102276c
  | 6, 10 => 0x52d29057f81290a2b138584011a2c03632b1508088e62498429014901414141
  | 6, 11 => 0x988635830814601e979063049204380a0129088a1a24018801178b0223438323
  | 6, 12 => 0x329014163621a602b07170101012b081a31081a4817851a29172a0805854999
  | 6, 13 => 0x1630862880c42695b4e1a01174141837f202d8b01082b193e1e236008080101
  | 6, 14 => 0x32e010329830309015f37636c8a34729a0801080560014101261901148a2383
  | 6, 15 => 0x32b0841173f018203491e23510229011c1c451902498e41499b863060012928
  | 6, 16 => 0x198523849f83084901496c08019e058108012b01059d8408857f844e019c1741
  | 6, 17 => 0x1011901086301302e354921098b01410101211a60090117418f632b31088a22
  | 6, 18 => 0x3d08831762011f2b0105210117293c6c6329491d03100e298190013b49620101
  | 6, 19 => 0xa08f038860087f288830172f120f7f4e0183230813206383192b1929012b0108
  | 6, 20 => 0x229312a1e0108292ba15a0117011a3420930163080117218101020301083b8a
  | 6, 21 => 0x18f010883030101010808201983090109031717210241a2039582011a0e0e34
  | 6, 22 => 0x602a20092617492b217d7d0805920901011a4983a408a393015b1e941a080143
  | 6, 23 => 0x240283080141090149083d3d284101886060491917658b011441a5016963017e
  | 6, 24 => 0x6a888a0860832611112b178a1e851717628429018b5b17498b0e941783a62903
  | 6, 25 => 0x10e081701019503010835711a63889d1729086c1a01812029a72860222b0831
  | 6, 26 => 0x6c372b4992170903228e2b9b8e1a942b88412b1a8241080162a83186291a211d
  | 6, 27 => 0x1a9249d022b244988192205234129011a3512295e693a0a0c310a1360139d29
  | 6, 28 => 0x63332941625b01818b01280883187f1a08ab49080e6caa017e6c2908491d636c
  | 6, 29 => 0x7f63316c8a4901120862836c0c2b08948303a3018f0101028101680102880101
  | 6, 30 => 0x1437930183176949858163633a203b010801019d080426177f2d302d2b179402
  | 6, 31 => 0x8817893341290108600301088a0808011c8869ac816c8f812363568819011401
  | 6, 32 => 0x8096363638a6c982b010149601717171f8b5e08401a77170120ad830e291101
  | 6, 33 => 0xaf291c3b091a178a6c4149011781012993ae191d69631a630229332a03010801
  | 6, 34 => 0xa808495b292917b001082d6c2b082ba3017f601a842960018a5b630808630820
  | 6, 35 => 0x1192f01292b60600701820129011760632426010183012c8a63890101298f2b
  | 6, 36 => 0x9902928834347a01332b01412b49638301609808377f5e33861f012881606c08
  | 6, 37 => 0x162349831a2201633141626803880883881a2b19037f0155292a010103012008
  | 6, 38 => 0x10e09499001944998030169080535012b01a817011f015b5e172901ac08082b
  | 6, 39 => 0x10f1a49018f9208490108683181410108336029b10898858309334c201a1d88
  | 6, 40 => 0x860190a8830157011229230c0893081a998390010e692b851a01b20501840101
  | 6, 41 => 0x1a2933051a02250183081888832f411e8301012b150831178a02010209014102
  | 6, 42 => 0x172b081b29b51e1799016cb41708172b4c86900141b30e49015b5b037f031a17
  | 6, 43 => 0x881e630909032927630968602b410101018b2323010188080101088b0301012b
  | 6, 44 => 0x18b080105011501010108019d1423577fb62908381901ac931e010e0a17941a
  | 6, 45 => 0x9d2937b7012b010104377e2901231a092b0763081941494929012b958f011741
  | 6, 46 => 0x83495b176c2b084908600182012b01015b89016c93412b6c607f29291a814901
  | 6, 47 => 0x1f7f01017f8f01442b087f8329080201812914411e084981217f011708251713
  | 6, 48 => 0x31845d084117013f6c028417033f03888517606008018b1d0108191760012304
  | 6, 49 => 0x941481940909014131b9016301011960010108855e20b86e310e01011917269d
  | 6, 50 => 0x6c43201917299d252b0863630e08018f63632e0508a3011d17010817011b057f
  | 6, 51 => 0x20e1f01010184310201072b01054d02174968498f17490141606c4e0a8a4637
  | 6, 52 => 0x18450298f8383018f8f2801ba8a01080848056c01016301638381017f885a9b
  | 6, 53 => 0xbb17034117014331072b013423aa012b2b6088090160381a8a94089425852983
  | 6, 54 => 0x947182011a16898803030108496c636c3709880808076b2060016301019d8860
  | 6, 55 => 0x49080888030595291f1f81469423299b0b2b36010802021a38bc1a1760088a01
  | 6, 56 => 0x82008026c3729010902013302490201178f01099060073498831e7f5b88292b
  | 6, 57 => 0x2ba87f0129015317088370258b8808838402880182090e0192955b8201090860
  | 6, 58 => 0x463f016933331731191e012b2f2f92296308930823016c2766031a8f20bda81a
  | 6, 59 => 0x6999290199838f592c09638a2b49299d491a1a0119221a9d170820831703411a
  | 6, 60 => 0x832983831d63172e8b09480e5b19492b167f6383be0101176328059217920101
  | 6, 61 => 0x4c2b4c8388082d671a63050f63277f01252b885808370269011708084608ac08
  | 6, 62 => 0x11018b0149290101171a4149488717295549855a6905833b0119292331015b1a
  | 6, 63 => 0x8601050160022b6c88011a0103576005572b086c011a2025631a3a182c014937
  | 6, 64 => 0x1d086c08412b01311a0e08190101904a052962172e1b632b4955416c82074127
  | 6, 65 => 0x38011a010141a3927f012c84412d29bf8a4f03525e418a2d60017f0103692963
  | 6, 66 => 0x24016362011763c048170e2b0101819d050101012b888517010181200301151e
  | 6, 67 => 0x338201631a812908020f233508296c0301010105026c54098a266c070190091a
  | 6, 68 => 0x21292901290108039508297f4160012b01201a49016383c11763631708011b49
  | 6, 69 => 0x812412301162b98151701842b08c22b63a10149860101490190018531187f19
  | 6, 70 => 0x63492083018f410801081b1a350801010160086302173f1a8317032909173d1c
  | 6, 71 => 0x4101018a8a01011711082257856c418501c34c8408011b6201032b8393810301
  | 6, 72 => 0x6cc46315630109600f41122b011e014688831a01173a08158a41872e3d294109
  | 6, 73 => 0x2029016c31941a0302236085021a01010e9484021727080108018f080e2b017f
  | 6, 74 => 0x2b01840401178a8401086001013a17010801088b092b02031a0808480101086c
  | 6, 75 => 0x31011a33088f080901607f6801088601052f4963ac2b1a6c051a88082c2b2901
  | 6, 76 => 0x17010801273c17a3414101057f0f014908015a193520232b012b9308931e0249
  | 6, 77 => 0x2010808882f0116161823027f696c49207f85082b03290801050201016f0824
  | 6, 78 => 0x8211786490301706c2317416cc51a941c7f0f2b630833942902024919040849
  | 6, 79 => 0x230957011701092960183103630801202902026c831a492b198b41016cc68310
  | 6, 80 => 0x1012727094c017f93291e7f63212bc70b6c0801018317811703080101010401
  | 6, 81 => 0x1010b01c9416c0e010937201a19220ea10101c85b41931a019532088a214108
  | 6, 82 => 0x87f60cb17931a630501371707601b572c602c884923015b2b292bca2b08aa08
  | 6, 83 => 0x1c41cc940101020102170163495b0e7f418a01814e2920010e089d18290e0331
  | 6, 84 => 0x76290101010102491a3a01412d012d08012029601760376c01
  | 7, 0 => 0x88010108600895174186902917171701608217869001172908291a0108170117
  | 7, 1 => 0x2b2b92608881290188178817951a291701858584841717490841018129171731
  | 7, 2 => 0x10163178690602901291708012917828517010149085b632988018217174908
  | 7, 3 => 0x318f864117952929630101179263410801018aa3171795cdcd080160176c1717
  | 7, 4 => 0x6c0129828360081717081749178f8817170101011729016c17839201171a0881
  | 7, 5 => 0x8888019008299301939da30801082901296c088301011729296017a3018f2917
  | 7, 6 => 0x8a171a9d01172929291763310829929d1701171731174949017f290895082b08
  | 7, 7 => 0x8a1701638393cea3637f17176c0149299360170817630129ce29636317170801
  | 7, 8 => 0x9d5b7f080117018317830849012917292b88838f8f2929080ece171749177f17
  | 7, 9 => 0x8930141019201082b17087f0801292929296c08299401292b01292917080183
  | 7, 10 => 0x8080101172901015b010129089441017f296c1701171783088f9d9d292908cd
  | 7, 11 => 0x49491701087f2929ce17ce0894081a016c17088a8a7f08171794016363015b6c
  | 7, 12 => 0x1708295b17082b2b0101170829292908417f29291708838317081a8b29310141
  | 7, 13 => 0x17018b29880101170101a308018584178b29017f01290808830117296c820117
  | 7, 14 => 0x117490108081a310188172b2985298417010160889494178584291717412b08
  | 7, 15 => 0x1729018108cd010801088b294129010108ce0860010886cd9029310829292b08
  | 7, 16 => 0xe01cd3117842b1717
  | 8, 0 => 0x291717172917172929
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 4 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_112 : ∀ i, 112 ≤ i → i < 121 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 121 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1213 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 1200 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1213 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432)))) (range_split (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592)))))) (range_split (range_split (range_split (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 (range_split z5_720 z5_736)))) (range_split (range_split (range_split z5_752 z5_768) (range_split z5_784 (range_split z5_800 z5_816))) (range_split (range_split z5_832 z5_848) (range_split z5_864 (range_split z5_880 z5_896))))) (range_split (range_split (range_split (range_split z5_912 z5_928) (range_split z5_944 z5_960)) (range_split (range_split z5_976 z5_992) (range_split z5_1008 (range_split z5_1024 z5_1040)))) (range_split (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120))) (range_split (range_split z5_1136 z5_1152) (range_split z5_1168 (range_split z5_1184 z5_1200)))))))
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
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1354 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1344 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1354 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split z6_1136 (range_split z6_1152 z6_1168)))) (range_split (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 (range_split z6_1232 z6_1248))) (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 325 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 325 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_59 : Lower dom_59 roots_59 goal_59 10 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 8, 12)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (9852622234491784191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130353__k11_aux

theorem PEqualNP.Outside.V_meta_130353__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852622234491784191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852622234491784191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130353__k11_aux.upper, PEqualNP.Outside.V_meta_130353__k11_aux.lower⟩
