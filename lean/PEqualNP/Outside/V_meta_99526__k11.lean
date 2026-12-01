import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99526__k11_aux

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

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfcfcfcfcf0f0f0f0a0a0a0a000000000fcfcfcfcf0f0f0f0a0a0a0a000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccff00ff00ffff0000cc000000ffffffccff00ff00ffff0000cc000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffcfffcfff0fff0a0a0a0a000000000fffcfffcfff0fff0a0a0a0a000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffcfcf0f0f0f0ffffa0a000000000fffffcfcf0f0f0f0ffffa0a000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcfff0fff0ffff0000cc000000fffffffcfff0fff0ffff0000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcfff0fff0ffffa0a0cc000000fffffffcfff0fff0ffffa0a0cc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_103
def pairsG : List (Nat × Nat) := [(4, 68), (5, 37), (5, 69), (6, 70), (7, 39), (7, 71), (33, 37), (34, 98), (35, 39), (35, 99), (36, 37), (36, 100), (38, 39), (38, 102), (64, 68), (65, 69), (66, 70), (66, 98), (67, 71), (67, 99), (96, 98), (96, 100), (97, 99), (97, 101)]
def r1sG : List Nat := [4, 5, 5, 6, 7, 7, 33, 34, 35, 35, 36, 36, 38, 38, 64, 65, 66, 66, 67, 67, 96, 96, 97, 97]
def r2sG : List Nat := [68, 37, 69, 70, 39, 71, 37, 98, 39, 99, 37, 100, 39, 102, 68, 69, 70, 98, 71, 99, 98, 100, 99, 101]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73697937466692, 38514102256677, 73817722799202]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3f0f33b8cc8376ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fd2a5fd7f5f33b8cc9776ffeaad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 72), (10, 26), (10, 74), (16, 48), (18, 26), (18, 50), (24, 26), (24, 56), (24, 88), (32, 48), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (64, 72), (66, 74), (66, 98), (80, 88), (80, 112), (82, 90), (82, 114), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 10, 16, 18, 18, 24, 24, 24, 32, 34, 34, 40, 40, 42, 42, 64, 66, 66, 80, 80, 82, 82, 96, 96, 96]
def r2sG : List Nat := [72, 26, 74, 48, 26, 50, 26, 56, 88, 48, 50, 98, 56, 104, 58, 106, 72, 74, 98, 88, 112, 90, 114, 98, 104, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [90341957447706]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x380fe001e007e000f1c719b30dbff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fea89e15fe92bf1d739b31dbffa905
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 64, 72)] (by decide +kernel) (by decide +kernel) low_103

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_103

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (8, 72), (10, 26), (10, 74), (12, 76), (14, 30), (14, 78), (16, 48), (18, 26), (18, 50), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 26), (24, 56), (24, 88), (28, 30), (28, 60), (28, 92), (32, 48), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (64, 68), (64, 72), (66, 70), (66, 74), (66, 98), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [4, 6, 8, 10, 10, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 24, 28, 28, 28, 32, 34, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 64, 64, 66, 66, 66, 80, 80, 80, 82, 82, 82, 96, 96, 96, 96]
def r2sG : List Nat := [68, 70, 72, 26, 74, 76, 30, 78, 48, 26, 50, 52, 84, 30, 54, 86, 26, 56, 88, 30, 60, 92, 48, 50, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 68, 72, 70, 74, 98, 84, 88, 112, 86, 90, 114, 98, 100, 104, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90357895540834, 30985511120922, 90340713186376, 88081562999368]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74d37497c977c76deb4900c2cb3e6da2db
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab41414141414141414141414141414142aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa154015401540154015401540154015402222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015554888888888888888888888888888888880000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5461b065261a065426906426180675426165432106
  | 7, 0, 0 => 0x5426106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1fffffffff0001e1e38f8e3f001fffc000000fc00003fff000001ffe3ff8ff0001fe03f00fc0e3999980e6dafffe000000000
  | 0, 1 => 0xfffe01fc0ff03f03ffffc000fff1c66667f19250ffe0003fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaadb6f48224be1e38f8e3f921fffd24d008fc0aaaffff4866dfffe3ffaff4495fe03f22fc1e3999989e6daffff5552490b7
  | 0, 1 => 0xbb6a01fc0dd03703f5550000b7e1c666676192506de0002db2ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d147cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def pairsG : List (Nat × Nat) := [(4, 68), (5, 37), (5, 69), (6, 70), (7, 39), (7, 71), (8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 76), (13, 45), (13, 77), (14, 30), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (33, 37), (33, 49), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (36, 37), (36, 52), (36, 100), (38, 39), (38, 54), (38, 102), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [4, 5, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 28, 28, 28, 29, 29, 29, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 36, 38, 38, 38, 40, 40, 41, 41, 41, 42, 42, 43, 43, 43, 44, 44, 44, 46, 46, 46, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [68, 37, 69, 70, 39, 71, 72, 73, 26, 74, 27, 75, 76, 45, 77, 30, 78, 31, 47, 79, 48, 49, 26, 50, 27, 51, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 26, 56, 88, 27, 57, 89, 30, 60, 92, 31, 61, 93, 48, 37, 49, 50, 98, 39, 51, 99, 37, 52, 100, 39, 54, 102, 56, 104, 45, 57, 105, 58, 106, 47, 59, 107, 45, 60, 108, 47, 62, 110, 68, 72, 69, 73, 70, 74, 98, 71, 75, 99, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [91324277212232, 47405187936282, 47344821547301, 91444639969378, 91385652987930, 50702343019056, 90358248187204, 91445780819994, 107009598435426, 91444402799714, 90280600225096, 47464812398640, 73732431422788, 106837799748706, 90340595803440, 91358973872708, 21075658220848, 31951895539738, 47378037876016, 106743076428336, 47378038463024, 48499024927536, 47378038856240, 88081915520324, 47344823452709]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 178
  | 7 => 1213
  | 8 => 860
  | 9 => 54
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa990e37524c367152416ed1d
  | 6, 0 => 0x5b4f5ad35a555c3d594311d4591270ca5756e43656bd98f5547876834f4093164b8b1aed4a219f0044c61fa643b1291840f7fddb3e7625563df2c24f3d18ce7a3c51d2f03a6640ed39f884fc3930020a37dfaaab3701c37132abe6ee3183af9a3036dd682f2692c02b8d077627b79ab027a6832926ab5bfe266d1d9b2477c40b23c80736239b21872194f11f1fed9b801e76861e1d27a6011c0e6c1f1b9785251abe8bf519dbbd3517f6bf5a169e6bf714b1784311f1ff960f9d6f050e12d0350dd5866d0dc1fa3a0ae0a36a09f6570c098a5cdc08f52f320863b3ff0688e20005b63531051c24d204e9cd9003fd8a5d03eb20ac037eaeac02d734380143d8e0
  | 6, 1 => 0xb74318d0b70fdd23b6df2707b65ab9e9b6084fcbb1d081b6b1c02771b1375680ae5fe4c3adf4fb33ad970ceaad56a50dac079c3faa80b562aa548321a6777ed6a67553c0a53b2935a0951ecfa05a13529dc332a19cb5ef6e9b8d484a99dfe77a993439e698e38e0997da9f8191a07a389108873190afb8a68cf978fa8cdb9e198b930eeb897eaa8989553ce18809dede8726f31a7e50a6c87e35d5067c1d81f77bc86bd27a82e5ef793e80fe789afcba7644686e7557dab8741cb3e77154150d6dd277926c9e7fc76c874a056a9b3ad2695fc4eb68fe8341686ad0dc66cc2bb064b0d45f63daface6376ddbb6174f8ac5fcc97555f923f9e5d27794d5bb3103d
  | 6, 2 => 0xff3698dffdcb68d2fd6dbd65fb2a693efa1040bff9a67601f67313e6f18d6a8fef243276edcc7bdeed202ef6eb450315e71f2b4be6284eb4e5df723be3eb31c9e3e5d85de00b236ae001ab86df6cb3d4df4548b4dd3fb556dcafa99fda845e97d8f9859ed8d8de04d7c6c58dd7b84166d7775cadd6666a29d52bc7c1d2e88a5dd26c3992d12d4ba0ce0d8d77c8dfabb6c76d15a1c62ebf49c4257fddc405e489c067cfb8be5b156abce47d3abbec721bba78e074ba3e9c41ba278a0db96108cfb8775904b7de0f00
  | 7, 0 => 0xbda75390b54e87e0b4507a70b2abbb60aef37990ac65b250a91bd830a8a9ccb0a5779500a3f68350a35e04f0a16031a09e8b8d7098f4acd0983b5a90962ca520959526e0929abb70926aba6089a90f108809e49085b4148083b5b8507b3f6a50778739c072f7f9a070f914506d0221406931115067fba6506702c4b0648ba3e0585680905674f4a054191a10508f76c04d04f7504cf7e7604c274a2046c56c70453a7160439375003d63cb303afe77803688d6503652a72030ddf9002f1115b02dd727602d6b59702af43b602a5da0702884e510285c8da0268c7ad0218019b01e3fbdb016262400161eef301520e1400e34541005a07ef00569969002483ea
  | 7, 1 => 0x1b072cbb1af6cb6c1ae511771ad7126d1a8c942419fed26a19edad7f19c4bac9198d37cb191b9f8b19011df918cbaa3a188ddd571874ded017bbf6e5173fb09716d9da46166030cc163d2d1716144a3015e1007b1549759115230a39150382cc149189b61426747f13feeb2a13b60eb113b0aa691385109f137d159a13608136134c178f132f3bae12e3be4f12d7441512b0971f12a578e8124b489e12456c1d12373fbc11bc74d31175c094110fb50c1101aadf10c2f50510820ec2106f59aa101329a20fd4a5750f69f3ba0f4c529b0eda3acc0eb85e880e9ae28d0e657e930e18e35e0e150fb00df55ab60d1898a10c902a490c110c300bfb55720bdd0f76
  | 7, 2 => 0x27de9f9a27db75e527daf61927780b052757fe68274327e326c7b7642678b849265d7657263cde682634f4c4261e37b4261946f32604191425d99be225463403252081eb24a7126b2490f6362457c9732449b05c23daaaca23d66c0123b2bb5a239587482304fb0d22fe1ce922ee679722bed460226f8be6221de1df21e0260021c3230321abed41216729a020d44a15208cfc25205b4efb2014f6c61f4122561ef4430f1e502afe1e4bb9171e40051e1d9d66c01d5aa8681d1043301d0e8a871cfaceec1cf51ab41cd68fb91cbc460c1caf01861cadccc41c9b82401c8e841f1c71e4881c5e9a9f1c1b4f211bf5e1041bf0ceec1bbca6341baa94c31b61e0a3
  | 7, 3 => 0x3403f10633a2557d3397d085338cd1a733754a0433754981332d825e32dee43232c06a0632988ce5328181fc323481533233e70f3204fa4d31d426d33164e7e831554b2230fc9c9530f2eb1130e893b330c1874830be6335307d7e7c2fce003c2f9746aa2f3b37e52f3605002f1cdf502edc79862ea2529b2e8cb5ee2e0e63d32dcef4e22dc2dfc42d81fb0b2d3c4e342d0d35552d054bb12cc663a72cbc7aba2cb24ee02c8f927f2c0bc31d2bf013192bba257a2ba205482b4459db2b03cfe62ad468722a97ccdf2a6230c029e3487529b8cb43295b6156293cc1c1293bf0c2293a71f928fb3b4428f0bc2c28e7344628a985ec287b3a16284d8d9527e6dd35
  | 7, 4 => 0x4128b85840f7fddb40cb0ceb40b0f8cf40ace5ed405f465d405d4138403878c83fd7371e3fc3efb63fa462ac3f7e665d3f61959f3f4384b93f0ca2f23ecf1afe3e9e3d9f3e1573a43dab0aa53d7f4eaa3d6d90453d6763583d459d153d306db33d2e821a3d18ce7a3ce3d1683ca71c6e3c766e513c323fe83c1464d73bcbb1963bc32dcc3bac22e33b6da7023af7f12a3abcb91e3a6dfa2b3a676995399419c33988666438b4604b38a5bb7e3853108737ccf38237be18d537754f5e3760f95236a54b323652973f364a855436269e4a3601a23235e429ae35c8ed5935bd43ca35b23fc735a094a834f2d6df34ee810e34dbcbf634b1ebf2349475af341521d8
  | 7, 5 => 0x508cb8125025c54b50163bdf4f794c924f27baa24f2366ae4eeebebe4eddeff44e50438c4dec75334dd37e114daf738d4d9065bf4d3320ad4cfe34a34ce7ac624cafc42b4c940c4e4c83a5fa4c7868a14c4d22944c1affd44c0a31dc4be2eb4c4ba9c4c84b4d97c54b1f58a54afd6da54add0e754abd17144ab3b23d4aa167104a77870c4a0ee071496638ed494dc8ea493c11254935f307491384b748be5a6148471d164793b53d472b46ac46ec3db946dbfe3246cafe81469fccb946343317457ccba745553f8844902830448c154e446036eb43c02be1432281ad428bfec1428814b94286ca78427d6d004201beb641ff797741f4a305417fc0944173eeaf
  | 7, 6 => 0x5d8b50955d6411ef5d46a2d75d448e255c5e68305c16ec3d5c13339a5c09abb45bf9ce315be1c1aa5bc1c96e5b50d13e5ae63bb05adb56825ac8fa975ac3412f5aa9b1995a7d058d5a7aa1765a5319465a51b0685a25d2055a1bbdbb593190ac58e63e395843081a5801c42a57e3f66c57ba3e1f57070c4f56d087e556cf2e8f56c64e4356bd98f55688b65756689e2a56650c9956522feb563011c755e5f96d55d15a3455cf124055ae46e15578dbed556ef3b3556012295542dcad548765b6547a4150544eb8ef5430fa3953877f18535f21fc5302960f52f635d452e892b352ab4345525c0700522f72ed51fe637951f7db025171bdfd5149e0dc50ffbcde
  | 7, 7 => 0x6cc13a4b6c6033e76b828e3b6b34f9f16b12ba756b04a4196af397156aef6af06ac5e3956ac05b686a9942516a8fa54c6a58b33e6a38353a6a28163869840b4f68c8312968825ff868810486684a55ba6849dfc26810f87c67f50e0767cdcc3e67a33ad9678a283067886c836770f194674db0906749437767479495671fb6516713076566f2a251661882bf6609cdbe65b64721658cbf666566451d64f409c664e7d4c5641f14036403b65763e67dd5639ff5ea6368653462d1bbfe6200f11861d3d5a461c4ca0961b2090b610723526105ed1760da198d5fe8db155fd6dc105f57bf115ef28c9d5ece81bf5ecd89fe5e84028c5e0d79de5e0501665ded0e41
  | 7, 8 => 0x7c91b8dd7c867c877c674eb07c35fc257c2253c97c0960437bf5e21c7bbd82d77b7453dc7b6994847b3cfa317b34023b7b2246947a7d51517a5ea19079f6d08479f31e1879bc33b479a21aeb78c7fc7178c3b67878bfda437897571878804a3378550142776d562d7708dc6a76f25705767f722f767e664a7664c19b7622e5dd761b003275b65fd375ae762f7528379b74ffc07c74e94e55737fb8a6737288607321822a7318b35072cd55e772cc7d5d721be5d971d4fb0671b922287199e6aa70f86d2570b89b5770abd6ca708c04e0706e71056fbc41e66f41c2ea6ece9a516e3170506e295eb96e0f47026e05440d6df680d76cfe579d6cf2899a6ce79336
  | 7, 9 => 0x8750cffc874670d286d2dcde867f2035864f6fe9864a1761861c2e0f860a47fc85ab3a868583aa2985553dd6852758b684a701bb84a63bd984a2c00d8494356b84931988847892e484554d61844e15b2842f58ea842ce84783fff40483ad5b258395fa12834dc40283085bea82f8a7a782e3420f82c6b67682649a208225cf01816731008159c9f0812d36fe80b0623380a90889809ab3838094519480761e0080295af17ffcc4f07f34ac6f7f20a91b7f16c98d7ef0b9af7ebd748f7e92f75d7e8830077e6a77537e1cc0b37e1641fe7e0913087ddc08ac7dc3de7e7d9d1b4f7d814a4c7d7fd5b67d4e079d7d475ee27d172f8c7d16a8c67d0d2faf7cc9d928
  | 7, 10 => 0x96d51fb796cecf1f96c78a5796c5f82596bb7341966ea3a3965f42d896416d52960ed426957fab21955aa24e94f64d1294b35c5a93fa080b93dbdd1893d1fa3b9346e566929de29c91a1805b915194519113a2ba9110daea90fc68cc90faa97290c20f4b90864efd9079741d9066cae39049f0bb90243caa901edd42901e67d38ff2cada8fd751e68f7116658f5dd3288f4736618f0439188ed4892f8ec594d28ec3545f8ec322f78e1bccad8de891008db7dae48da333cb8d4c72af8d32f1478d31ab898d30e9e78cccd5118a89fb0789d827e989b5f810898c180c896d434e8959ec9e88856b3a8850a225884a06e7881f9cfd88100a5d87ef607b875bae16
  | 7, 11 => 0xa46037bda445b05fa3597091a323c780a3120dc9a2ff69a9a2feb719a2d4b0bba1bba7cca1af4b50a1237ddaa0d0ad3ba0c97d86a07a6f98a020cf0ba01091eaa00a0aa49ffe549f9fe3b1b99f8d96e79f73db939f25729f9f215fbd9ef5815a9ea443139e9ddfd89e4b06549e1e2fe69dede79d9d65f69e9d45d37e9d39eba59d1992669d12b76f9cee39879cda10aa9c89ed749c05d7fc9b8d484a9b7673659b7335b09b680f909b0e5f319abd2e659a8db0ae9a552cae9a3f7dfe9a1ae87b99f4be9d99d39a8b99a96ef6998ff080996a544a9969f8b999664168993a630598dce2479871d748983f724e97be88cd97bb0c79979656a29736616196ec295d
  | 7, 12 => 0xb55bb435b50cda0bb4b0f075b48a66c7b45b3c1bb41304f0b3c3bd06b363f10bb357b0b5b30c7f63b30ac071b2df2d80b2d23b4ab2ab907ab1aaa775b17be717b11e3baab07e9a02b03d9177b0040d53aff5525cafaa1dc6afa095e0af7c2f46af48b1b9af2f93d3af2ac814af24759caeb1f0d4adf88a58adc0bf04adbefb81ada54cd5ad97e07ead861ba3ad3a037dacf8b329acc4bd5cacbd1471ac65e7a8ac5bd2c7ac16f3faac1622fbabcaee65abbdb91cab92c3c0ab15b541aa1d5a1ca9f41e6da9c19100a9be5ca7a9979555a84c7657a7df69cca7dcc229a76b286fa6d67604a641fffca620dd3fa5df2d46a586cc79a500c3e0a4a9a228a476667b
  | 7, 13 => 0xc1275bc5c11c134cc10ff2eac047c27ec042572fc041c7febf83f7c1bf7ad17dbeba3ef0beb67797be86551cbe7605d9be5b156abdd6c696bdd2b3b4bdbd99c6bdaa96bcbda6d551bd816734bd67066dbd635636bd482c64bd3adb21bcf52ed7bcd86f7ebcbcc066bcb82618bcb499b3bcaeb2babc62989dbc21c0afbbc40b66bbb0548ebba7e2a8bb623642bb4add57bb3b416bbae5d9d9bace1b3bbabe8c3ababbfff4baa00935ba7e2584ba3e9c41b9b0e6b0b966b376b94cd0e8b8d0c4b4b8a17599b89a4bd5b87a7b33b7d46b43b7c8b347b7b5fe2fb7ae08a2b7a1f54db736e016b72f2cf1b5c78f63b5c738d6b5c72fceb5a40fa5b57b861fb578de4e
  | 7, 14 => 0xcd679067cd3d5fe9cd3421fbcd2dcdf1ccfc7b30cca9240dcc88d239cc56b154cc493475cc478247cb761153cb214f4fca468591ca0578e5c97b1a82c963e4c0c94fc850c945605bc8a0bafdc89a8419c871f6cbc861f688c844a082c813aa97c7b683f0c76e04fac76058dbc7560acdc71ad989c716a2d2c7155fabc6c25750c6ba2a7fc657596fc61e73d1c5fce653c5c6048cc5bbbe75c5baed76c56fb8e0c56630fac537b917c5032ca6c47e3942c47709d4c4418cf6c43be9b6c42598aac3f8e2d3c3a8c66bc3a53f24c3377371c3376a2fc2d8d9ffc2aac395c21db6f2c219e298c1ef4465c1e6d52bc1dcdf04c1bd220bc19019f2c18604b2c1609695
  | 7, 15 => 0xd92f797bd8c02ba6d8ab8c6dd82b1f97d8233b4ed81694bbd8034276d79fc674d7547389d74b9fccd72631afd71006a7d70bc4e8d6ecf6dfd6cf9d79d670a0d3d64c5e49d634f5a4d633f60ad6076318d600ba5dd5d00441d5669d3bd4f3ebffd4a41cafd45cea96d44bf036d4467142d43d7296d42cda16d41b73c1d40d082cd39f0defd34c6c91d3497174d345fb93d31f1a50d2f06e18d2c617f7d275bea4d25b7666d240b5b8d2270463d202a09cd1ef8b61d17678aed16d7dc2d15ac8aad14c61b5d0e8f49cd07c3b97d02833bad0201f3dcfcce651cfc1de9bcf8fac33cf38cdaacf007eb0ce30afc8ce143b7dcda85886cda5c937cd97494dcd7b9949
  | 7, 16 => 0xe3fe676ce3e75bade3e02e5be3d9d697e3aa4360e35afae6e32084a6e31ab5a9e29b2344e21090ece169774de14ef3e7e144e1cae1366727e11b01c6e0cf0ae9e0cbc117e0b01c0ee08e32fbe06310b9e02ea024e01c9ac7dfc005fcdf2502f8df0f2d53df0df2f6deea97d0debbf3e3de50faa1de495e59dda7b50cdd989cf2dd749ccbdd5f9754dd5737c6dd4a099fdd3d3700dd3a5e15dd141044dcef6347dcdc3decdc8ee90edc8abbcedc40dd8fdc3e8f5edc185a64dbef145fdbc2816ddb8b9fa6db3e52f8db38df51db33a2eadb2d4183db2135bedae8fa02dad63e3ada8f5cb3da89dfb6da86b84eda576289d9ec8cf9d9c529f5d9b8e341d969bdae
  | 7, 17 => 0xf3a53ff6f31cbe89f2cf0fadf29d48ebf264f621f25056e8f1ee5b8bf16413b5f11ab34ef0e53804f0b3f493f0900a86f024e4b7efd58197ef1d2838ef189e53ee84adb0ee6744aaee0f2c2aedc8dd90edc280a3edbdd211edb1d2a7ed853575ed6113afed4a3ecaecfd6279ecfc9ad4ec953893eba62559eb9028f0eb8a2c20eb31f22aeb1ba777ead446bdeab87239e9d746efe9d2a346e954da0ae8a85c02e878840de84f7ceae839ce3ae83190e8e81538b7e7e1bd1ee776ca17e73c13c8e7216365e618b202e5fd3d0de5d3c32de5abbc3ae5a6d24de592816be5661d35e519b546e4e67999e4d0d922e4b5c37de4ae3a4ae4ae07dde485ba91e468f3df
  | 7, 18 => 0xff237150ff1d93dafed01455fec8e3d7fe52d258fe172c6afdc0814afd5d2f32fd29e40ffd1ec5d8fcead502fcd36892fc792c06fc5978d2fb765baafb3c0fc5fb3400ebfaebec65faa06856fa82cad5fa73d564fa6d2ca9fa3c768dfa0e9511f9573119f94e73fef93ef3d4f906bdb1f8b26794f870220ef860be5ef85763bff8534844f84907b6f7aedcd5f78595cbf77d9447f75ce064f7481018f72cb833f6fc0241f6f0e634f6c7e8b2f66e5f27f6598d22f5e99d22f5aa601df5a78820f54f39fbf53ae9b1f510b050f50333f7f4f61812f494a606f48dc47df47418e3f4264e6df4216b0bf3ff4328f3d228a1f3c3f0e4
  | 8, 0 => 0x13b0aa6913a622901398ef5013741cbf136e7e0313172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1147512f1134d98b10cf47f7105fae6e100673930fd78a7a0f6354fd0f4b63b70f3fa5900ebf39420dcb36fc0dadfa5a0dac57240cd5cba30c96cc030c5d09e50c51f0e90c0d30c80bfe0a830b0609310adca4e30ab35a530a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609de22d109b19a3509362f25090539cd089092cb0833f081074f616d072f7f9a072b442104e2615e04d92638039fa6b50335e21d030b9f2e02c61e3b029f3d030207384501203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x2770017726c7b764264ef7d72629e4ba2617efd52603f20d25eb3ab625c7729b25050bbd247c3e7f24582c8423d66c0123511c7e2337f35b224ab55921fceae3216a7a5e211ed87820fe59dd20e98c7920e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f1de2f31d6cc1251d29cf891cf51ab41c92f1f71bfa5e071bcad3701b7a5e6c1b37b0251b2c93f61afe2ed51ac0a6871a8a871e1a69146e1a19358c1a18ad0219d9378519adf713198c707319056fde18d249fc18c949bb1884162217d0b1b817beeb92179e92531795e89715ecdf7b15c9f8f41526407d14e4c63814675938143b447a13f1825713e03d4013b9b299
  | 8, 2 => 0x394fb8b4392c4c5d38b59803379bce5137933a5537839df33758d8c136c21e2336b8da2f36703f893670394336650291360b263135d682b235a63ddb351f28e73517af4534f2412834ee810e3415ef49340a2dc33380ffa7333debc0321af59831a90883316461b030f8a76830ef0df930e2f8b830be63352f407caf2efa42272ee480802ecb0af82e8161812e5e87332e5ad0f42de250752dc2dfc42d964cd22d8fa4172d85324f2d616a342d5eedfb2d121e5d2cfa0dc62c6d94d32c54b4db2c07c3d52b7606152b61d0852b1fd4852adb030f2a9d954d2a7f57d22a4383fa2a23fcd82a134ad929ea602029cf964b292cd5a028e43b1e28d33cda27b71d74
  | 8, 3 => 0x4b68370a4a3e12424982a83a493fdda948c49ed0485d335648262bfc47aa8650479eb2bf479b573f4747e7a84732c7a14729fcca4719203d46a7880d467d24f346710d20465f8381462e36a1460f732745d30e8d45c7f056454ab35b451c491b44a1f9124464ac9d4424224d43ef3faf4328eb01431145a44273a13c4210a9cf41a5e610416b83fa4129e34b4127055140cb005240bb7374404bf199403b100f4005044c3f6bf1183f22939f3f2081f13ee651823edf9d383ea9d6383e8e344a3e70b6583e26646d3d4653de3d4090303cecc7523ceb48163cd658e83c5548163bef7fd43b20111c3acd677c3ac240543ab9038339def1f939a40a0839a231d3
  | 8, 4 => 0x61437d3a60de9ed75ffebdc45fe8db155f42f66a5f09e6af5ec4e5225e76f40d5e46c38d5e10b92b5df314645d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c8529465c5f392f5c5e68305c13339a5c09abb45b5f44915b104e755b0a368f5abc8ed05a659f515a3189ca59e10fc758afec95583fe4dd57b36da45709eed657071c3856bc14ea5627727b55b0691a55802c59555817c955432b305531749d54faa4b654b439e852f4ce4052c743405288adbf528778155259d3f6520cb61851b693ab4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44d8b8bdc4d1f0d0a4c976bcf4c3413564c197ce34beff0934bb054c54b7de220
  | 8, 5 => 0x72f0848b72de8bd97265fc27724be98d723112c2716e180b712e11c7709f29e0709007b3706ee5426ffb47d66f18262b6efb5b9c6ece9a516ecdba586e9f6f316e99fac66def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ccba2d86caaddd26ca5b7746c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6bd100ab6b6945db6aef6af06ad2bbe86aad1ab56a43e0666990f250698745fb6905f1de689a8b936810f87c67fe436467c38335668492776633c4bb65a3f96a659bd6d46589e6d0650d0185648b31c7641f1403640b0b2163e72fb7639ff5ea62e4a8246256236e623d59bb61ea5a3f61da8d7c61c4ca0961aab76f619d587e616e6cfb
  | 8, 6 => 0x80bf2f2980761e00805cdfa18059a252800a23d07f4e6f717ee18e567eb1fcf27e66cd0b7e439ce07e29734e7dc3de7e7dbe67387d8efbe07d7af2fe7cc55b347c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a4f05177a4dbe1a7a4a86af7a32246e79fe75a079eed83c79eac4a4796de2c778bbf1df789c2ad6781bbe8877a9b5ef7761408c7703944876f5200b75f5044775ae762f75a3384475799391756a51b37546e97a74b531aa744b2fc67433b9e77432ac4a73f5bfea73f2d57473ed845973e2a59b73d6544573c806ee739aba4d737fb8a6
  | 8, 7 => 0x90bff9e990bb5efa904481bd903fd50c9016997d8fd5b8278f7e85b78f76f72b8f532f108f0439188ed83cbc8e53f6198e158a828dbb17a38d9f7cfb8d8d8c8c8d7050208cf9d90f8ca426748ca08ee28bf9ac1f8bd5dd3d8b46ae338b44b64e8b313f378af104c38aebb8cd8abc432d8a59084f8a31c075896c6154891d8b73890870db88f3d1a288d9bf08887fc3178836d176878f7c00878bfb77873e4523873abcfc873a781286b3f4e8869920c38679d8ee863e8dca85e9baae85d3cf8785a5fba684a4eb098494356b846c584a845f52cd84554d6183f51b858379858d834f78638338b34d8335bccb8319792382912c5381825f168160916380f86743
  | 8, 8 => 0xa390573ea381d7eaa2dc573ea2856c09a23a47c4a22ad984a1f93924a1893cd7a1798e48a1227608a0580e3aa01ea3699fe86e8d9fdffdca9f796eda9f7083209ea809f79e7fde839e57715f9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79c702a6a9c2db8489b2729919af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd99563c299953801d98a02c339856c76d980b9786973ed5bb971b78fa971b0b0c971576b396bfd52d96207c3895a5e4029579d74f95244d0694f64d1294964da3943c37c093ef512a93ed392e936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e7692239134916cbbed9117501e
  | 8, 9 => 0xb87c35b6b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db63c66bbb6074455b428e0a8b4005fd8b3a73663b398956eb30751c1b2fefee4b2eae545b2b08fa7b270e6dfb1b9b89cb1aaa775b1835a13b12b8a76b0def860b0ba412eb0a24d24b074c118afe6373aafb0ccd5af3dcd76ae5f719fadeac070ade478c5adb40031ada8e087ac857047ac4113c9ac36fad4ac0707d9aba938e9aba72f48ab5143c1ab31a285ab24231eaaf8f363aaab0016aa83b7faaa0ea173a9dcb0daa90a9eb1a8b166afa87d0737a86d7689a7b45779a7a52599a7451c10a7325707a6b6a45ca69ea38aa6132c8fa5efcd55a5e1048ba5979a20a53e5d47a4bc5e18
  | 8, 10 => 0xce077de0cdfdc547cd75390ecd3d5fe9cd087d4bcbf8a2e1cb9ed109cb10881bcb0bf4d2caada87dcaa8a944ca6f605dca5fb61ac9dc7472c9a9074bc963e4c0c95ae30ec949d226c93813c2c88e04d1c8056c20c7b2b977c78ef939c665ab70c6160ec4c5c05a0ac5abd254c57e8c6bc56e85b2c4fea445c4c3a943c4724e40c3a8c66bc397ce49c35c2706c31a71ffc2938dd3c2797b39c24a4dcbc23db30dc2054b3fc1d0a481c1c7c6d9c1162fb5c01f313fbf45b7d7be9151c1be3cff8dbd29a123bceb6dddbcd86f7ebca76cc7bc99bf6dbb004d94baf6b536ba7e2584ba6412eaba5dd02cba193071ba0fad65b9a197a3b94a71c2b917cd8fb8a6039a
  | 8, 11 => 0xe4fa4eb6e4ee52bee48b24f7e3e7eb29e3db6be9e24d3f82e231d891e1e9a166e19a597ce144e1cae11b01c6dffc3c88dfdf8bdfdf80c0bcdf7e4a35df632782df333469df3041e7deea97d0ded08536de2301cdddcd7784dd836026dd5b127fdd4e61d9dd2676c2dcae7700dc400327dbfc84aadb9cc1d4db6181a4db22e5a3db1011a3da67937eda3bba91d9d02d79d980a4dad92f797bd8a058a1d8233b4ed76b586dd7575791d744e4e4d64c5e49d621e117d5a17579d57b2f68d56e1b5dd54d50f2d4950c5cd46d5c29d4289873d4029aa7d3803890d3261dd9d303e22ad2ef3c3dd2cc32a8d220727dd134612bd1300d07cf7e006acf1e1ca8cee4c0d7
  | 8, 12 => 0xf6775773f60d202bf5fca222f5d284e5f589f083f52ca743f50052a3f4eb2b32f4d26aa8f4a87c20f498f3c6f43ab31cf3af6996f3481209f2d80fa1f2cdd8a2f29d48ebf1b3c92ff1585dc2f1551f9cf0fa02bdf0f93e04f0f52b22f0ca0198f0c94cbff0af7675f09d6ea6efa70086ef8f5aa1ef56e089ef463ff4eee682d4ee5db8d9ee5c5056ee4e9137ee43f5cfee18f3a5ed6113afed4cb68ced407379ec49cb77ec02065ceb9a0147eb94363ce955a311e92179cde89b55bce81538b7e7b46f4be7a23e5ee7919837e7489cb8e7484ecae6c9add1e6b6c017e682d354e65117a9e646e807e642a797e60659a2e605e7c2e5b3348ae548998ee5439b84
  | 8, 13 => 0xff6babe3feb4916afea82cddfe9888c1fe1aa226fe120a71fe02d276fdcbb131fd95197efd6648a9fcfd74c7fcd07d12fc519ce6fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2fa8ae9a3fa7fc083fa3b72c5f9cf5244f98822def8213c27f7e6f7f4f7e43a7df7705476
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000cccc0000ffff0000cccc0000ffccffccff00ff00ffccffccff00ff00aaaaaaaa00000000aaaaaaaa00000000ffffa0a000000000ffffa0a000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffaaaa00000000ffffaaaa00000000ccccccccccccccccccccccccccccccccffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fff0fff0fff0fff00000000000000000
  | 0, 2 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffccccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 3 => 0x3333333333333333333333333333333300000000ffffffff00000000ffffffffffffffffffffffffffff000000000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a033333333cccccccc33333333cccccccccc00cc00cc00cc00cc00cc00cc00cc00fffcfffcfffcfffc0000000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 0, 4 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffccffccff00ff00cccccccccc00cc00ffffffff00000000ffffaaaa0000000000ff00ff00ff00ff00ff00ff00ff00ffcccccccccccccccccccc8888cccc8888ffff000000000000ffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 0, 5 => 0xffffffff00000000ffffa0a000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffcccc0000cccc0000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccccccc0000cccc00000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fff00ff0000ff00ffff00ff0000ff00ffcccccccccc00cc00cccccccccc00cc00
  | 0, 6 => 0xf000f000f000f00ff00ff00ff00ffffffffffff00ff00ffffffff00000000fff0fff0fff0fff0a0a0a0a0a0a0a0a0ffffffffcccc0000ffffffffcccc0000ffffffffffffffffffffffff00000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff000000ff000000ffffffffffff0000ffffffffffff0000
  | 0, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffaaaaaaaa00000000ffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000000000000ffffffff00005555ffffffffffffff00ffffff00ffff0000ffff0000ffff0000ffff00000000ffff0000ffffaaaaaaaa88888888aaaaaaaa88888888
  | 0, 8 => 0xffccffccccccccccffccffccccccccccffffffffcc00cc00ffffffffcc00cc00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff000000ff000000ff000000ff000000ffffcccc00000000ffffcccc00000000fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ffffa0a0ffff0000ffffa0a0ffff0000
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a000000000ffff0000ff000000ffff0000ff000000ffffffffffffffffffffaaaa00000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffff0f0f0fff0f0f0aaa0a0a0aaa0a0a0fff0f0f0fff0f0f0ffa0a0a0ffa0a0a0
  | 0, 10 => 0xfcfcfcfcfcfcfcfc0000000000000000fffff0f0f0f0f0f0ffffa0a0a0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0ff00ff00ff00ff00ff00aa00ff00aa00cccc0000cccc0000cccc0000cccc0000ffccffccffccffccffccffccffccffcc
  | 0, 11 => 0xffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccfffff0f0f0f0f0f0aaaaa0a0a0a0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcccccccccccc8888cccccccccccc8888ffffffff00000000aaaaaaaa00000000cccc3333cccc3333cccc3333cccc3333
  | 0, 12 => 0xf0f0f0f0f0f0f0f00000a0a00000a0a0ffffffff00000000ffff000000000000cccccccccccccccc3333333333333333ffffccccffffccccffffccccffffccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300000000000000005f5f5f5f5f5f5f5fffffffffffffffffa0a0a0a000000000ffffffffffffffffff00ff00ff00ff00
  | 0, 13 => 0xfcfcfcfc00000000fcfcfcfc00000000a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0ff00ff00ff00ff0000ff00ff00ff00ffffffaaaacccc8888ffffaaaacccc8888ffffccccccccccccffff0000cccc0000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ffffff00ff00ff00ffffff00ff00ff00
  | 0, 14 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaffff0000ffffaaaaffff0000ffffffffffff0000ffffaaaaffff0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffcc00cc00cc00cc00ffffccccffffccccffff0000ffff0000cccccccc33333333cccccccc333333333333333333333333cccccccccccccccc
  | 0, 15 => 0xffffffff00000000a0a0a0a000000000ff00ff00ff00ff000000000000000000ffffffff0000000000000000ffffffffffccffccffccffcc0000000000000000ffffeeee00000000ffffeeee00000000cccc8888cccc8888cccc8888cccc8888cccccccccccccccccc88cc88cc88cc88ffffeeee00000000ffffaaaa00000000
  | 1, 0 => 0xffccffcc00000000ffccffcc00000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0ffffffffa0a0a0a0ffffffff0000aaaa0000aaaa0000aaaa0000aaaaffffff00ffffff00ffffff00ffffff00ffffffffffffffffffffa0a000000000ff00ff00ff00ff00ee00ee00ee00ee00
  | 1, 1 => 0xff00ff00ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0afffff0f0fffff0f0fffff0f0fffff0f055555555555555555555555555555555aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
  | 1, 2 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaf000f000f000f000f000f000f000f000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffafafffffafaaaaaaaaaaaaaaaaa333333333333333333ff33ff33ff33ff00000000000000005555555555555555afafafafafafafafafafafafafafafaf000f0f0f000f0f0f000f0f0f000f0f0f
  | 1, 3 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000eeeeeeeeccccccccaaaaaaaa00000000a0a0a0a000000000a0a0a0a000000000f0f0f0f0f0f0f0f0f0f0f0f000000000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 4 => 0x11115555111155551111555511115555ffffaaaa00000000aaaaaaaa00000000cccccccccccccccccc000000cc000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaaaaaaaaa
  | 1, 5 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaaffaaffaaffaa0000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaa555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc
  | 1, 6 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffff00ff000000000000000000fcfcfcfcccccccccfcfcfcfccccccccca0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 1, 7 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffccffffffccffff0000ffff0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffff5050ffff5050ffff5050ffff5050ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa0000000033333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ff00000000fffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffffffffffffffffaaaaffffaaaa
  | 1, 9 => 0xafafaaaaafafaaaaafafaaaaafafaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa03030303030303033333333333333333aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffafafffffafaffffaaaaffffaaaafffff0f0fffff0f0ffff0000ffff0000aaaaaaaaaa00aa00aaaaaaaa00000000000000000000000055555555ffffffff
  | 1, 10 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaffaaaaaaff000000ffaaaaaaff00000000000f0f00000f0f0000ffff0000ffffffffa0a0a0a0a0a0ffffa0a0a0a0a0a0000055550000555500005555000055550000ffff0000ff000000ffff0000ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 11 => 0x55555555505050505555555550505050ccccccccccccccccccc0ccc0ccc0ccc0cccccccc00000000ccccccccccccccccffff0000ffff0000ffff5555ffff5555a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff30ff30ff30ff30ff30ff30ff30ff30ff33ff33ff33ff333333333333333333ffffccccffffcccc0000000000000000
  | 1, 12 => 0xfcfcfcfcfcfcfcfcccccccccccccccccfffff0f0ffff0000fffff0f0ffff0000505050505050505050505050505050500000ffff0000ffff0000aaaa0000aaaa000000000000000000ff00ff00ff00ffffff333333333333ffff333333333333ffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaaffffffff
  | 1, 13 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaa00003333000033330000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaafffffafafffffafafffffafafffffafaf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030fffffffffafafafaaaaaaaaaaaaaaaaaf3f3f3f3f3f3f3f33333333333333333
  | 1, 14 => 0x3030303030303030303030303030303ccccccccccccccccccccffffccccffff00550055005500555555555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaffffaaaa0000000000000000000000000f0f0f0f00000000ffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa55555555550055005555555555005500
  | 1, 15 => 0xfffffffffff0fff0ffffffff000000003333333333ff33ff3333333333ff33ffffff0000ffff0000aaaa0000aaaa0000fafafafafafafafaaaaaaaaaaaaaaaaafffffcfc00000000fffffcfc00000000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcff00ff00fffcfffcff00ff0000005555000055555555555555555555
  | 2, 0 => 0xfffffcfcccccccccfffffcfcccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccc0c0ccccccccccccc0c0bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffffffffffffeeeeaaaaeeeeaaaa00000000000000000000555500005555f0f00000f0f00000f0f00000f0f00000
  | 2, 1 => 0x555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa00000000ffffffff55555555ffffffffeeeeaaaacccc0000eeeeaaaacccc0000ccccccccccffccffccccccccccffccffffff000000000000ffffffffffffffffffaaffaaff00ff00aaaaaaaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 2, 2 => 0xf0f0f0f0f0f00000f0f0f0f0f0ffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333333333333333ffffffffffffffff005555550055555500555555005555555555555500000000555555550000000000003333000033330000333300003333f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 2, 3 => 0xccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccccccccccc8888888888888888fcfca8a8fcfca8a8fcfca8a8fcfca8a8ffff000000000000ffff0000ffff0000cccccccccc00cc00cc00cc00cc00cc00ffffffffffffffffffffa0a0ffffa0a0
  | 2, 4 => 0xaaaaaaaa22222222aaaaaaaa22222222ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffffffff0000aaaaaaaaaaaa0000000f000f000f000f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 2, 5 => 0xffffffffffaaffaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000eeeeeeeeeeeeeeee0000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8333333333333ffff333333333333ffff00000000000000003333333333333333
  | 2, 6 => 0xffffeeeeffffeeeeffffaaaaffffaaaa0000000000000000ffffaaaaffffaaaafffffffffffffffff0f0a0a0f0f0a0a0ececececececececa0a0a0a0a0a0a0a0ffff0000ffff0000ffffaaaaffffaaaa00005f5f00005f5f00005f5f00005f5ffffffffffffffffff000f000f000f000afafafafaaaaaaaaafafafafaaaaaaaa
  | 2, 7 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffffffffffffffaaaaaaaaffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaccccccccccccccccccffccffccffccffbbbbaaaabbbbaaaabbbbaaaabbbbaaaacccccccccccccc00cccccccccccccc00
  | 2, 8 => 0x8888888888888888aaaaaaaaaaaaaaaa55555555555500005555555555550000ffffffffffffffffffaaaaaaffaaaaaaccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff011111111111111115555555555555555ffffffffffffffff5555555500000000
  | 2, 9 => 0xffffffff33333333ffffffff33333333333333330000000033333333000000003333333333333333330033003300330000330033333333330033003333333333f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000333333333333000033333333333333333333333333333333000033330000fffffffff0f0f0f0ffffffff00000000
  | 2, 10 => 0x55550000ffff000055550000ffffff00ff00ff00ff00ff33ff33ff33ff33eeeeeeee00000000aaaaaaaa00000000ffff0000ffff3333ffff0000ffff3333aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a000003333000033333333333333333333afafafaf00000000afafafaf00000000ff00ff00ff00ff00ffffffffff00ff00
  | 2, 11 => 0xfffcfffcfffcfffcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffffffaaaaffffaaaaffffaaaacccccccccccc0000cccc0000cccc0000ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00
  | 2, 12 => 0xaaafaaafaaafaaafaaafaaafaaafaaaf00000000000000000000ffffffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0fffffffff0f0f0f00000000000000000fffffff0ff00ff00fffffff0ff00ff0000330033003300333333333333333333fffffcfcfffffcfccccccccccccccccc
  | 2, 13 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafff0aaa0fff0aaa0fff0aaa0fff0aaa0ffffffffff00ff00aaaaaaaaaa00aa00ffffffffffffffff0000aaaa0000aaaaffffffffccccccccaaaaaaaa88888888fffff0f0fffff0f0ffffa0a0ffffa0a0f0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 2, 14 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fff0fff0fff0fff0ffa0ffa0ffa0ffa0fffffffffff0fff00000000000000000000000000000000055555555000000000f0f0f0f0f0f0f0f0000000000000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0eeeeaaaa00000000eeeeaaaa00000000
  | 2, 15 => 0xf000f00ff00ff000f000f00ff00fffffffffff0f0f0f0ffffffffa0a0a0a0ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ffffffffffffffff5050505050505050fffffff0fffffff0ffff0000ffff0000ff00ff00ff00ff0000000000ff00ff00
  | 3, 0 => 0xececa0a0ececa0a0ececa0a0ececa0a0ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ccccccccccc0ccc0ccccccccccc0ccc0f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 3, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000000000ff00ff00000000fffffffffcfcfcfcfcfcfcfcecececececececec5555555555555555505050505050505000f000f000f000f000f000f000f000f0aaaaaaaafafafafaaaaaaaaafafafafacccccccccc000000cccccccccc000000afaaafaaafaaafaaafaaafaaafaaafaa
  | 3, 2 => 0xfffcfffcccccccccfffcfffccccccccccccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00ff33ff3333333333ff33ff3333333333ffffaaaaffffaaaaffffaaaa00000000ffffffffffffffffeeeeeeeeeeeeeeeefffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 3, 3 => 0xfffffffffffffffff0f0f0f000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffff0000ffffffffffff0000ffff0000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffff
  | 3, 4 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffff3333ffff33333333333333333333000f000f000f000f000f000f000f000fccccccccccccccccccccc0c0ccccc0c0
  | 3, 5 => 0xffffffffaaaaaaaaffffaaaaaaaaaaaa5555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffccccffff0000ffff0000ffff0000
  | 3, 6 => 0x54545454545454545454545454545454f3f3f3f333333333f3f3f3f333333333ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffccff00ff00ffffffccff00ff0000000000000000000f0f0f0f0f0f0f0fffffffffffffffff000055550000555500ff00ff00ff00ff00cc00cc00cc00ccffaaaaaa00000000ffaaaaaa00000000
  | 3, 7 => 0xccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00033003300ff00ff0033003300ff00ffaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
  | 3, 8 => 0xaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00ffababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a0a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2fffffcfcfffffcfcffff0000ffff000000000000333333330000000033333333
  | 3, 9 => 0xfefefefefefefefeaaaaaaaaaaaaaaaaffffffffff00ff00ffff0000ff000000cccccccccccccccccccccccccccc0000f0f0f0f0ffffffff00000000ffffffff03030303333333330303030333333333fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0000000000000000000000000000000000000ffff0000ffff
  | 3, 10 => 0xfff0fff000000000fff0fff00000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000ffffffffffffffffffffaaaaffff0000fffffffffffffffffafaaaaafafaaaaaffaaffaaffaaffaaffaaffaaffaaffaa00005555ffffffff00005555ffffffffffffa0a0ffffa0a0a0a0a0a0a0a0a0a0
  | 3, 11 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ffffffffffffffff333333333333333333333333333333330000000000000000
  | 3, 12 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff000055550000000000005555000000000000000000000000aaaaaaaa00000000
  | 3, 13 => 0xffffffffffffffffcccccccc000000000000ffff000000000000ffff00000000fafafafafafafafafafafafafafafafaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000
  | 3, 14 => 0xffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000000000000555555550000000055555555ffffffffffff00000000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 15 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffff0000ffffffff00000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000
  | 4, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ccc88cc88cc88cc88cc88cc88cc88cc88fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 1 => 0xffffffffffffccccffffffffffffccccffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 2 => 0xffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffffff00000000f0f0f0f000000000
  | 4, 3 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa00cc00cc00cc00cc00cc00cc00cc00ccffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f0000000550055005500550055005500550055
  | 4, 4 => 0xfffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000
  | 4, 5 => 0xcccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111
  | 4, 6 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0cccccccc88888888cccccccc888888880f000f000f000f000f000f000f000f00ffffffffcccccccc0000000000000000
  | 4, 7 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc02c0a02408501c060080500140400c02004005
  | 6, 0, 0 => 0xb0381008c1e0018000300b00c1c0880060002100c020042000180002c030401f0780060000c02c1d00c0e041800030030700e0580060000b00c020481b0018000300b0081a0481960000c02c03004100018000300b0600a0480060001703003038100598000540b00c140400060000c02c0204c120018000300b00c110400060000f02c03008010018000300b00c0e034086
  | 6, 0, 1 => 0x30010030080e00180005c0b00c0e0401e60002f02c030080e0018000300b0380d08c2c60000c02c060381000180c0b8030080e0b40070000c02c030341f0b180003c0b018020380060000c02c030702b00180002c030382a0780060000b0a402038120018000300b060280480060002702c26038100018000900b0080e08c0060000c02c02094120018000900b00c0207c006
  | 6, 0, 2 => 0xc1003f00c0e00180c02c030080e0b43e7000240f4030080e0f180002c030080e0ec0060000c0e80303810001800030030080e0483960000700c02050380018000300b038090dc0060003602c03038100018000300b00c0e0d40060003402c060081200180005c2402c030080e60000b00c1c0381e0018000cc0b00c020383260000c0b803008010018000300b0c41c038006
  | 6, 0, 3 => 0xc1383f038090018001340b00c020384c60004b02c030080e0498000300b1280e0480060000c02c030384900180005c0c02c030381060000c02c4800c0e0018000300b11c030400061180b00c020383e001c0002c031140e0480060000c0b83f1100e00184302c030080e0f80070000c02c0e0402300180003042038090580060000b00c0e1041e0018000300b00c1007c006
  | 6, 0, 4 => 0xc1580b00c0e0018000900b00c1c0380060002400c02038160018000300b00c0a0400060000c02c0e154100018000303d00c0e0403c600003038100581e0018000900b00c0e1500060000c02c1d00c530398000300b1481c0380060004300c02144050018001180b140020140060003302c03038101318000300b0384f08c0060000b1080e0241e0018000300b00c4f07c006
  | 6, 0, 5 => 0xc01c060081200180003c0b00c021680060000700c02050050018000900b0c4020380061180c02c3f03809001c000900b00c020ac0060000c100030081f0018000300b00c280400060000b074030080e165800030030380d0582c60000f02c030082800180003003008580480060001502c060080500180005c0c02c030384f60000c02c021541215d8000900b00c02088006
  | 6, 0, 6 => 0x170300b00c1007d8000300b0fc030386160000c02c0e0a8230018000300b00c220400060000c02c60038090218000300b00c2a07c0060000c00c0e040160018000305f02c030400060000b00c0e0341e0b18000300b00c5e040006000170304000c0203980008403008010140060000c02c030385d0018000300b0401f08c0060000c00c5c0381200180016c030080e048006
  | 6, 0, 7 => 0xc02c031a8101a58000300b0c40e0400060000c1a00b0381000180005c0c02c030382a60000c00c0e0586700180002c6600c020383e60000c02c03008121958000306400c510400060000c02c1c038230018000300b00c630480060000c02c03038620b18000300b00c2b0400060002702c47008050018000300b00c1c07c006000170300b0381008d8000302e02c42038006
  | 6, 0, 8 => 0xc0b8030082b0018000307200c021cc1260002402c520080e0018000307200855048006000170300b00c1c03980002c03008710480060000c02c03008700498000900b00c020380060000700c6f008120018000300b0386e08c00600030084030381000180002c03038100780060000c00c0e13c160018000300b0080e0486d60006c02c03008140018000306b00c02048006
  | 6, 0, 9 => 0xc02c420241f0018000300b1080e0340060000b00c02038121f580c02c030080e0f87c70007b02c030087a0018000900b074030080e60000c02c031e41000180002c030384f0780060000c0b8310080e0018001e00b00c02038006000781c8030080e0018000303d00c1c0383c60000c1dc7600c0e0018000300b0080a04808600075084030080e0018000300b00c0e048746
  | 6, 0, 10 => 0xc01c0303810001800030030382a0580060000c208440381000180005c0c02c420380960000c02c52038100018000300b0fc280240060000c0381008c160018000308102c030080e60000c1c80303810001800030030401f0580060000c02c030086107d8000300b2000e0400060000c13803038100018000cc0b00c020387f60000c02c60038101f98000300b0fc0a024006
  | 6, 0, 11 => 0x2402c03038100018000300b1401a040006
  | 7, 0, 0 => 0xc02c030085a0480070000c02c60038121507e70000c02c020388b08c0070000c2280b00c021e80070003003c0b00c020380070000c02c03008890480070000c02c8800c020380070002702c260080e0240070002702c870080e0480070000c03c0b00c0207c0070000c0f40b00c1c0380070001510c0b00c020480070000c02c032181207c2c70000c02c030088507c0070000c02c030080e2100070000c00c0e1501620c007
  | 7, 0, 1 => 0xc02c030080e250007000300300b00c0e0400070000c03c0b0080e08c0070000c02c030081224c0070000c13803038121500070000c02c03038921500070000c02c860381208c2c70000c02c030086a0487c70000c00c02038910580070000c02c022140e08c0070000c02c03038122400070000b00c020381223c0070000c1b00b00c020380070000c02c03038122380070000c2340b1080e0480070000c02c4700c02230007
  | 7, 0, 2 => 0xc02c420081207c0070000c02c030080e2840070000c2800b074030080e70000c02c030080e27c0070000c2780b00c020380070000c02c030080e2740070000c02c030089c07c007000170300b00c9b0381270000c02c030089a0380070000c02c020481f08c0070003602c030080e0140070000c02c03008792640070000b00c02038980780070000b00c970080e0780070000c02c3f2581207c0070000c02c9500c0e014007
  | 7, 0, 3 => 0xc02c030080e2a40070000c00c02038122a00070000c02c030080e29c0070000c02c030080e1880070000c02c030080e2980070000c02c03008a504800700030084030080e0800070000c00c02038920580070000b00c02038200780070000c00c0e264100580070000c00c1207c54058007000a40300b00c020480070000b00c02038a30780070000c02c03008122880070000c1dc3d00c0e0480070000c02c3f0080a048007
  | 7, 0, 4 => 0x170d80b00c020381270000c02cb000c0e0240070000c02c032bc0e040007000170300b254030381270000c02c030080e264ae70000c0e8030080e01400700017030ad02c030080e70001502c031bc02048007000170300b00c0e0481070000c03812150230580070000c02cac0080e2ac0070000b00c0e0241e0002c70000c2a80b00c1f1500070000c1c80303812150007000000300b00c0e13c0060000c02c060080e024007
  | 7, 0, 5 => 0xc02c030080e2dc0070003302c030080e048b67000170300b00c02038837000270300b11c020480070000b00cb5008120780070007702c03038120780070000c2a8030081f0580070000b00c02038b40780070000c00caf2cc120580070000c02c600080e2647e70000c02c3f1100e024007000b20300b00c0e0400070001702c030080e0241e70003302c0326c0e0484c70000c02c03038b11500070000c2a80b0385408c007
  | 7, 0, 6 => 0xc02c03008220480070000b00c0e230540780070000c00c02038b10580070000c02c4200c0e0240070000c02c03038122f00070000c1c8030086a0480070000c02c3f00c0e2ec0070000c2e80b00c020380070000c2a80b00caf2cc0070000c2a87200c020380070000c02c022000e2640070000c138030080e2640070000c02c030080e2e40070000b00c02038b80780070003302c030080e2304c70000c02c032641f150007
  | 7, 0, 7 => 0x170300f02c030080e70000c1c8030080e2640070000c02c3f008280480070000c00c0e014540580070000c1c8030081a048007000170300b00c022140e70002702c2600828048007000170300b00c0e0400070004302c030080e0140070000c00c022641f0580070000c20844038121500070000c2f8030080e0480070000b2f4030080e078007000170300b00c020388b7000170303a00c020381270000c02c0e2645408c007
  | 7, 0, 8 => 0xc0080e26423058007000170300b00c020481f70000c02c9500c0e0240070000c02c50068121500070000c0f4030080e2303c70000c02c03008c607c0070000c02c03008123140070000c310030080e048007000c30cc0b00c020381270000c01c0303812150007000030080e23016078007000c200cc1038120580070000c3000b00c0e1500070000c00c02038380580070000c02c02038bf08c0070000c02c032bcb3264007
  | 7, 0, 9 => 0xc3000b00c1c0380070000c300030080e0580070004602c030080e014007000170300b0080e0482370000c02c02038c608c0070000c00c02038cc058007000170300b0fc960381270000c32cca00c020380070003602c030080e324007000c22a80b00cc10380070000c02c030080a2300070000c02c030080e3200070003602c030080e0240070000c1d40b00c020380070000c02c02038552300070000c02c3f00c0e31c007
  | 7, 0, 10 => 0xc202c033040e2640070000c02c0300412150007000030080e058830780070000c02c03038cf1500070000c02c520080e2640070001703003038121501670000c02c030082b0480070000c02c06008280480070000c1c8030082b0480070000b00c0203891078007000170300b108020381270001502c03050121500070000c02c033380e1500070000c02c03044121500070000c02c0300812334007000170300b00c020389c7
  | 7, 0, 11 => 0xc00c02038123540070000c3500b00c020380070000c02c030081f34c0070000c02c030080e1fc0070000c00c02038123480070000b18002038120787e70000c02c030080e1640070000c3000b00c02088007000d10300b00cd0038127000aa0900b00c0203800700017030aa02c03038547000300302e00c020380070000c02c4700c020140070003302c030081207c4c70000c1d80b00c0207c0070000c0e8030080e024007
  | 7, 0, 12 => 0xc02cda0081207c0070000c02c03008123640070000c00c02004120580070003302c020381208c4c70000c1d80b0080e08c0070000c02c030086a048d870004e00c02038120780070000b00c02038920780070000c02c02028120007e7000170300b00c02038d770000b00c0e264100780070000b00c1207c540780070001500c02050120580070000c02c1d00c0e0485470000c02cd600c020380070000c208440080e264007
  | 7, 0, 13 => 0xc02c030080e37c0070000c02c030086a0486970000c1c8030086a0486970000c02c03008de0480070002402c030080e264007000170300b00c0e2645470000b03812150230780070000c2a80b00c020040070000c02c03008dd0480070000c3700b00c020380070000c00c02038db05800700017030aa00c020381670000c02c020382334c0070000c02c500081a2640070000c01c030080e264007000152a80b00c02050007
  | 7, 0, 14 => 0xc02c0300811264007000aa02c030081f0780070000c00c02038163900070000b00caf2cc120780070000c02c020381238c7e70000b00c02038120780070007200c02038120780070000c02c03008282300070000c02c021541207c0070000c3880b00c020480070000c0f4030081207c3c7000170300b11c030081270000c3840b00c02038007000030081207c160780070000c1340b00c020380070000c3800b00c02038007
  | 7, 0, 15 => 0x330300b00c0e0400070002702c26038121500070000c02c03038510400070000c02c03008012640070000c3000b00c020ac0070000c02c030080e3a40070000c02c3f0381a0240070000c02c03008123a000700017030030080e2641670000c00c0239c12058007000020381208c160780070000c398aa00c020380070000c138030080e2600070000c02c03008e507c0070001502c03008142640070000c00c0e02454058007
  | 7, 1, 0 => 0x3302c030080e0144c7000170300b00c02038c670000c02c030080e3c00070000c02c030080e3bc0070000c00c02038123b80070000c02c02038e508c0070000c00c02038ed0580070000c01c0300812000697000270300b0fc0e0240070000c3b00b00c850380070000c2a80b00c0239c0070000b00c02038b1078007000aa02c02038230780070000c02c020281208c0070300b00c02038510f80080000c02c033ac123a8007
  | 7, 1, 1 => 0xc02c03008e72640070000b0080e264230780070000c0f4030080e048d870000c02c03008f60480070000c02c020a0120007e70000b00c02038380780070000c02c030080e3d4007000f402c030080e1640070000b00c0e014540780070000c02c030080e264f370000b00c02038123c80070000c02c3f00c0907c0070000b00c022641f0780070000c02c3f00c0e0340070000c02c03038f11500070000c02c1d00c02038997
  | 7, 1, 2 => 0xc02c03008fc07c0070000c02c030083e07c007000fb02c030080e0480070000c02cfa0081a0480070008211002038120780070000c02c06038121500070004602c03008140480070000c00c02038f10580070000c3000b0c402038007000000300b00c1007c0060000c02cf90080e0480070000c02c4700c020240070000c02c030080e3e00070000c02c3f0380908c0070000c02c032cc123dc0070000c00c0203810058007
  | 7, 1, 3 => 0xb1400206812078007000000300b0381008c0060000700c0203812078007000170300b00c023b41f70000c0b80b00c0207c0070000c234034000e264007000c002c030080e0780070000c02c02038550140070000c0f4030080e0143c7000ff02c030080e0480070000c02c03008123f8007000170307602c030080e70003302c030080e3184c7000030080e014160780070000b00c02038cc0780070000c02c03038fd040007
  | 7, 1, 4 => 0xc2a80b018020380070010600c0203812414007000170300b0080e3b42370000c0b80b0080e08c0070000c02c022301f08c0070000c02c03009040480070000c01802038120580070001702c03038121501e70002702c260080e2640070000c02c030090307c0070000c02c02038fc08c0070000c02c03009020380070000c02c030080e4040070000c02c020383e08c007000170300b00c02038d370000c02c030080a014007
  | 7, 1, 5 => 0x170300b00c020281270000c02c030090c0380070000c02c030090b048007000300840300801048007000170300b0080e1541270010a0300b00c020381270000b00c02004120780070000c02c030080e4240070001700c02038120581e70000c02c034200e0400070000b00c023380e0780070000c02c02068120007c70000b00c02044120780070000c41c0b00c020480070000c02c060086a0480070000c02c020a01208c007
  | 7, 1, 6 => 0xc00c02144124440070000c02c030085e2300070000c00c9b038120580070000c02c2100c0e0400070000c02c060080e2640070000c02c50008280480070000c02c034400e2640070000c02c060081a048007000170300b00c02038e570000c02c030080e43c0070000c02c030080e4380070000c02c030080e4340070000c02c030600e2300070000b00c02038db0780070000b198030080e014007000172a80b00c020381e7
  | 7, 1, 7 => 0x1140300b00c021a81270000c02c030080e44c0070000b00c0e024540780070000c02c03008790480070003602c03038121500070000c02c030091207c007000150300b00c0e0400070000c2a80b00c9b0380070000c02c032441f1500070007b2a80b00c020380070000c02c030383e13c0070000c2b40b00c0e1500070000c17c0b00c022300070003302c030080e0244c7000000300b00c0e0a80060000b074030080e0481e7
  | 7, 1, 8 => 0xb00c02038ed0780070000c0b8030080e144007000170311a00c020381270000c02c03009190480070000c4600b00c020380070000c02c020391208c0070000c02c03008280140070000c00c0e048100580070000c02c030381245c0070000c1d82100c020380070000c02c0e2445408c0070000c02c034580e024007000170300b0fc030380970001702c030080e2641e70000b00c0239c120780070000b00c0203915078007
  | 7, 1, 9 => 0xc02c02038550240070000005c0c02c030381060000c02c030381007c0070000c0b80b00c0e0002c70000c0f4030080e0243c70000c00c0247c120580070000c02c030391e1500070008d00d0003812078007000030080e024160780070000c02c03008010800070000c02c0326c0e2640070000c02c03038104700070000c02c030080e4740070000c02c03009084700070000c2a80b00c0e0400070000c02c0346c02038007
  | 7, 1, 10 => 0xc02d26008124940070000b00c02038100780070000c02c030080e4900070000c02c030381248c007000170302e02c030080e7000170300b00c022301f70000c03c0b00c0e150007000170312202c030080e70000c02c030086a3c4697000170300b00c02038fc70000c02c030080a0240070000c02c030080e484007000170300b00c020383e70000c02c03008bb07c0070000c0e803038121500070000c02c030080e480007
  | 7, 1, 11 => 0xc02c03008124a40070000c02c030601207c0070000c02c9500c0e2640070000c00c020388b0580070000c02c030080e2480070000c02c02050550480070000c02c03038990400070000c02c030481f150007000170300b00c020a01270000b00c02038f10780070000c02c03008124a06970000c02c030092707c0070000c02c02038bb08c0070000c02c02038120dc007000000300b00c1c038006000270300b0600e048007
  | 7, 1, 12 => 0xb01802038120780070000c00c020481f0580070000c2a80b00c860382c70000c02c030082b2300070002702c260080e260007000d105c0c02c030380970000c02c0e0485408c0070000c03c030080e0580070000c00c86038120582c70000c02c03008c707c0070000c00c022140e0580070000c02c6000c0e0400070000c4ac0b00c020380070003602c030080e264007000170300b0080e2302370000c02c030080e4a8007
  | 7, 1, 13 => 0xc02c03009350380070000c02c030080e4d0007000170313302c030080e70000c02c030080e4c80070000c0e8030080e2640070000c02c3f4c40e0480070000c02c0303930150007000240f40b00c020380070000c19003008512300070000c2a80b00c0207c0070000c02c030080e4bc0070000c4b803008124b40070000c1c8030080e0480070000c02c03008b907c0070000c02c02038c708c0070000c02c030080e2652c7
  | 7, 1, 14 => 0x170300b00c020391270000c02c032180e2642c70000c328030081207c0070306402c030080e0f80080000c02c03038100003c70000c02c030080e2c4007000170300b00c0e2445470000c10802038120580070000c02c03038590400070000c4dc0b00c020380070000c02c020141f08c0070000c02c03009380480070000c1900b00c0e0400070000c4dc7200c020380070000c02c02038b908c0070000c4d80b00c02038007
  | 7, 1, 15 => 0xb00c020393c0780070000c328020381208c0070000c02c030093b07c0070000b00c9b038120780070000c02c030093a0480070000c2a803038540580070000c02c030086a2306970000c02c030089907c0070000c02c030380d0400070000c02c310080e2300070000c02c030093907c0070000c1a00b0080e2300070000c32c0b00c020380070000c02c030080e0c80070000c2a80b108020380070000c02c0300828024007
  | 7, 2, 0 => 0xc02c420080e2640070000c17c0b00c02014007000170300b00c02038bb7000170300b0081207c2370000c02c030080e5040070000c02c030085e0140070000c02c030080e5000070000c02c020389908c0070000c02c4700c1215000700030084030080e2300070000c02c3f2580e2640070000c02c030600e0140070003302c6600c020381270000b00c020393f0780070000b00c02038124f84c70000b00c020481e4f4007
  | 7, 2, 1 => 0x170300b00c020394770002402c030080e048007000170300b00c0e0485470000c02c03038090000870000c02c030080e5180070000c02d4500c020380070000c3000b00c02038007000172900c02c030081270000c02c025101208c0070000c00d000381250c0070000b25403038120780070000c5080203812058007000ad02c030080e0780070000c00c0e264540580070000c02c030082d0486970000b00c0e04810078007
  | 7, 2, 2 => 0xc02c0300812534007000170305f02c030081270000c02c030080d07c0070000c02c03008125300070000c02c0352c0e264007000170300b00c02178127000170300b00c02038c770000c02c0300812528007000c203c0b00c020380070000c02c020ac1208c007000170300b00c180381270000c02c03008125240070000c02c030085907c007001482340b00c0e0480070000b00c02038830780070300b00c02038050007c8
  | 7, 2, 3 => 0xc3000b148020380070000c01c032bc020480070000c550030080e0480070000c02c03008010480070000c02c9500c0e54c0070000c02c03008125480070000b00c020388b0780070000c02c0303951150007001500300b0080e04800700017030030080e0481670003a00c0203812078007000c20300b00c0e0400070000c00c02038c60580070001502c03008140480070000c02c020385908c0070014f02c0300812538007
  | 7, 2, 4 => 0xf02c030080e0780070000c02c03038100580070000c02d560080e0480070000c02c020241f08c0070000b00c86038120782c70000c02c030080e55400700017030aa02c030080e70000c01c030080e0e00070000c02c020380d08c0070000b00c022140e078007000170300b00c020141f70000c02c310081207c0070000c02c4700c022640070000c1a00b0081207c007000170300b00c02038b970014802c030081207c007
  | 7, 2, 5 => 0xc02c03038100780070000c02c021a81208c697000170300b0080e01423700030084030081207c0070014802c020381208c0070000c02d5c0081207c0070000c02c030385434c0070000b00c020481f0780070000f02c030080e0500070000c56c0b00c020380070000c02c030095a0480070000c02d590080e0480070000c02c03009580480070000c02c030080e55c0070003302c03038121504c70000c1d80b00c0e150007
  | 7, 2, 6 => 0xc02c030600e0240070003300c02038120584c70000b0080e048230780070000c1d8030080e0580070000c02c030082b0140070001502c03008140e00070000c02c03008125840070000c02c03009600480070000b0fc9603812078007000b202c030080e1640070000c02c03038140400070000c1dc0b00c0e2300070000c02c030095f0480070000c02c030080e3900070015e0315d00c0203812700017030ca00c02038127
  | 7, 2, 7 => 0xc02c030080e5940070000c17c0b00c02024007000332a80b00c020384c70000b10802038120780070000c00c020381634c0070000c02c030085e0240070003302c030080e2e44c70000c02c030600e5900070003302c030080e0496370000c0900b00c02038007000c00900b00c02038007000170300b00c020393b70000c1383f0080e0480070000b00c022c41f0780070000c5880b0080e048007000170300b00c02038997
  | 7, 2, 8 => 0xc02c030082007c0070000c02c034400e2480070000c5a40b00c020380070001501c0300814048007000170316802c03038127000aa02c03038540780070000c02c03028121500070000c02c030089807c0070000c02c0325c0207c0070000b0080e2c4230780070000c02c0e154121500070000c02c030080e59c0070000c02c030080e0496670000c19003008510140070000c0f403038121503c7000030381215016078007
  | 7, 2, 9 => 0xc02c030241f0002c70000c02c030080e5b0007000aa00c02038160780070000c02c030380d0002c70000c00c02028120580070000c02c030080e3c40070000c00c02038165ac0070000c02c030080e5a80070000c1c8030080e3c40070000c02c030980e0400070000c02c030086a0146970000c02c310080e0140070000c1a00b0080e0140070003302c030080e2644c70000c02c020389808c007000170300b00c020ac127
  | 7, 2, 10 => 0x170300b00c020380d70000b11c03008120780070000c2a80b00c0202800700030084030080e014007000170306400c021441270000c02c020382008c0070000c3000b00c02038f370000b00cc1038125bc007000170300b00c020396e70000b00c0e264540780070000c00c02038e50580070000c1c80300851048007000000300b1080e024006000170300b00c020385970003402c03008140480070000c02d6d00c02038007
  | 7, 2, 11 => 0xc0f4030080e2643c70000c02c030383e1500070000c0fc03038090580070000c02c030080e5c4007000170306802c02038127000175200b00c020381270000c02c03008b807c007000030080e26416078007000170300b00c023741270000c1dc0b00c1207c0070000c02c03009700380070000c02c060080e0480070000c02c034400e0480070000c0f40b00c0e040007000170300b00c020241f70000c02c0e024230002c7
  | 7, 2, 12 => 0xc02d7500c0e0400070000b00c02038c60780070000c02c030080e0497470000c138030080e230007000170300b00c0e3b45470000c02cb50081208c0070000c0b80b00c0e1500070000c02c032301f1500070000c02c030080e5cc0070000c02c030080a2640070000c02c032180e0400070000c02c0303809001727000170300b0080e0242370000c02c600080e2307e70000c02c0203855264007000170300b0c402038127
  | 7, 2, 13 => 0xc02c0e2305408c0070000c00c02038fc0580070000c5e4030080e0480070000b0080e0481e5e00070000c00c020383e0580070000c02c031100e0400070000003003038100580060000c00c02039770580070000c02c3f00c0e0400070000c02cbd00c0207c0070000c02c030a0121500070000c02c030082b0240070000c02c03008125d8007000170c02100c02038127000170300b570020381270001702c030080e0481e7
  | 7, 2, 14 => 0xc02c03008124f40070000c02c02038125fc0070000c02c030080e4f00070017e0300b00c0e0400070000c0f4030082b0483c700017030030080e3b41670000c0b8030080e0580070000c00c022301f0580070000c02c030080e5f40070000c19003008510240070001702c030080e2c41e70000b00c020397c0780070000c02c02068125ec0070007b02c030080e0480070000c02c030080e5e80070000c02c0303810248007
  | 7, 2, 15 => 0xc02c03008730486970000c1a00b0080e0240070000c02c03038100004c70000c2a80b00c020a0007000170300b00c020389870007602c030080e078007000170300b00c970080e70000c0080e230230580070018102c030080e0480070000c02c02154120006970000c02c03039801500070000c1c8030080e2300070000c00c020a0120580070000f02c030080e0004c70000c02c030080e4fc0070000c084030082b048007
  | 7, 3, 0 => 0xc02c03008282640070000c02c021a8550486970000c02c020389108c007000170300b00c0e0242c70000c02c030098304800700030084030080e0240070000c02c03039121500070000c00c0207c1620c007000170300b00c020382070003302c030080e1640070000c1dc0b00c0e0140070000c02c030089107c0070000b00d82038120780070000b00c02038d30780070000c02c030086a0246970000c02c310080e024007
  | 7, 3, 1 => 0xc02c03009890480070000c00c0203912058007000330300b00c020380d70000c02c03039881500070000c02c03009870380070000c00c0e244540580070000b0080e154120780070000b00c02038126198570003d00c02038120783c70000c138030081207c0070000c02c030089207c0070000c02c032641007c007000150307200c020480070001502c06008140480070000c02c036100e0240070000c02c600081207c7e7
  | 7, 3, 2 => 0xc01c030080e2300071180c02c3f0080e0480080000c02c036340e040007000170300b00c02038b870000c02c020389208c0070000c02c0e2641008c0070000c02c1207c5408c0070000c02c030080e6300070000c02c0e0242362c007000170300b00cb50081270000b00c02038e5078007000170307702c030381270000b00c020398a0780070000b00c02028120780070000c208440080e2300070000c02c030080e478007
  | 7, 3, 3 => 0xc0081207c23058007000170300b2f4030080e70000c0b83d00c020380070000c64c0b00c020380070000c3000b00c0e0400070000c2080b00c0e0400070000c02c036480e0400070000c2a80b00c021680070000c1c8030081207c007000c26440b00c0e0480070000c02c036400e264007000170300b00c0e2305470000c02c0363c0e2640070000b00c02038126380070000c03c0b00c020380070000c02c500081a230007
  | 7, 3, 4 => 0xc02d9700c0204800700017030030080e2301670000c02c031a80e0400070000c02c03178121500070000c02c03008b107c0070000c2a80b0081f08c0070001502c03008142300070000c02caf2cc1208c0070000c1c8020381208c0070000c02c03008112300070000c0100b00c020380070000c02c03009960480070000c02d950081a0480070000c02d9400c020480070000c00c02038bb0580070000b0fc0303809078007
  | 7, 3, 5 => 0xc02c03038990a80070000c02c02038b108c0070019d00c02038120780070000c02c03038100007e70000b00c020383e0780070000c190030082b0480070019c0300b66c020381270000c02c600080e0147e70000c02c03038992380070000b00c02668120780070000c00c0e048540580070000002c03038100780060000c1dc0b00c0e6640070000c02c03008012300070000c02d980080e0480070000c17c0b00c12150007
  | 7, 3, 6 => 0xc02c030099f0389970000b00c022301f078007000c202c033041207c0070000c00c02038c70580070002703c0b00c020380070000c02c030083807c0070000c02c1d00c020388c70000c02c030080e4c00070000c2a80b00c0e1500070000c0b803110020380070000c138030080e0140070000c02c030099e0380070000c1dc0b00c0e0240070000c02c030141f1500070000c02c03038b91500070000b00c02038fc078007
  | 7, 3, 7 => 0xc02c020383808c0070000c02c03009a004800700017030030080e0588370000c208440081207c007000270300b00c0e0400070000c02c0e0145408c007000170300b00c020389170000b00c020a0120780070300b00c020381a0f80080000b084030080e1640070000c02c022641f08c0070000c02c3f00c85038007000000900b00c020380060001702c030080e3b41e70002e02c030080e0780070000c02c030381a040007
  | 7, 3, 8 => 0xc1c8030080e0140070000c02c03038991500070000c01c030081207c0070000c3000b00c0207c0070000c02c030086a0485770000c02c03038ab0400070000c2a80b00c1c0380070000c00c020141f0580070000c02c03008126880070000c02c96038126840070000c02c03008cc07c0070000c00c02038b90580070000c02c06008510480070000c02c03009924700070000b0080e23023078007000c202cc10381208c007
  | 7, 3, 9 => 0xc02c030085e2640070000c02c3f00c0e2700070000b00c0269c126980070000c0080e014230580070000c02c02038cc08c007000170304e00c02038127000170300b00c02038927000170300b00c0e264107000170300b00c1207c5470000c02c030080e6940070000c02c030600e2640070000c02c030080e690007000f403c0b00c020380070000c02c422180e0480070000c02c030393b1500070000b00c02039a3078007
  | 7, 3, 10 => 0xc2a8ca00c02038007000170300b038121502370000c02c03038100006970000c6a0030080e0480070000c02c03008282600070002702c260080e230007000460300b140020480070000c02c030080e2fc0070000c17c0b00c022640070000c02c030089a0ac0070000c2a80b00c02088007000f40300b00c0e0400070000c02c600080e0480870000c3000b0080e08c007000270300b008110480070000c02c030381008c007
  | 7, 3, 11 => 0x170300b00caf2cc127000170300b00c020381270000b00c02038840780070000c02c036a80e048007000170307200c020381270000c02c5000c0e0400070000c02c030080e6a4007000000300b00c0e0342c60000b00c02039120780070000c02c030ac121500070000b00c0e2445407800700017030030081207c1670000c10c03008510480070000c02c03008ce07c0070000c02c030700e2640070000c00c0203899058007
  | 7, 3, 12 => 0xc02c600080e0247e70000c208440080e014007000170313602c030080e70000c19003144121500070000c328030080e2640070000c02c020041208c0070000c02c1d00c020481f70000c02c036ac0e0400070000c02c030385915000700017030020381208c1670000c02c03008222640070001502c020501208c0070000c5a40b00c0e0400070300b140030080e0f80080000c02c03008db07c00700017030aa02c030081f7
  | 7, 3, 13 => 0xc6bc0b00c020380070000c02c030080e5440070300b00c020382d0140080000c138030080e0240070000c0f4030085e0480070000c02c030241f1500070000c02c030080e6b80070000c02c02038126b40070000c02c030380d1500070000c02c03009ac0480070000c02c060080e2300070000c00c020ac120580070000c0f40b00c020383e70000c02c02038db08c007000170300b00c02038b1700017030aa02c02038237
  | 7, 3, 14 => 0x3302c030080e0484c70000c02c03218020383e70000c02c031a812150697000170300b00c0e0145470000c02c31038121500070000c1a00b038121500070000c02c030080e0481970000c00c02038590580070000c02c500081a0140070000c2a80b00c020ac007000170300b00c022641f70000c01c030080e0140070000c02c3f1800e0240070000b00c02038bb0780070000c17c3d00c020480070000b0081207c23078007
  | 7, 3, 15 => 0xb00c0e048540780070000c234034001207c0070000c00c020241f058007000170300b0080e2642370000c02c030080e34c0070000c00c020380d0580070000c02c0239c1208c0070000c02c600080a0487e70000c02c03008ed07c0070001702c030080e2301e7000173080b00cc10381270000c02c02038126c40070000c2340b00c0e040007000170300b00c020383870000c02c0e0245408c0070000c02db000c02038007
  | 7, 4, 0 => 0x170300b00c02038cc70014800c02038120580070000c02c036d8020480070000c02c02038ed08c0070000c02c030082b2640070000c02c030080e6d40070002702c260081207c0070001502c03008140140070000c6d00b0080e0480070000b00c18038120780070000c1c8030080e0240070000c02c03008110140070001703082110020381270000c02c03038126cc2c70000c02c030080e6c8007000300840303812150007
  | 7, 4, 1 => 0xc02c030080e6e40070000b00c0e2c4540780070000c02c030081007c007000170300700c020381270005f02c03008120780070000c02c030080e6e0007000150300b018020480070000c2347600c0203800700017030c002c030080e70000c02c03008010140070000c0080e024230580070000b00c02178120780070000c02c030080e6dc0070000b00c02038c70780070000c00c021a81205869700017030030080e014167
  | 7, 4, 2 => 0xc02c03009c207c0070000c704030080e0480070000b00c02038b90780070000c02c1d00c020380570000b00c0205012700007001bf0300b00c026f81270000b00dbd038126f00070000c02c02038126ec0070000c57002038120580070000c1900300851264007000030080e048160780070000c02c03008f107c0070000c02c030080e6e80070000c2a80b00c021a8697000170300b14002068127001482a80b00c02038007
  | 7, 4, 3 => 0xc02c030080e7100070003602c030080e2300070000c02c030080e70c007000170540b00c02050127000170300b00c023380e7000170300b00c020441270000c02c9500c0e230007000030080e2c4160780070000c02c02038f108c0070000c300030080e3f40070000c2a80b570020380070000c02c030080e0f84c7000aa02c030080e0780070000c02c020381008c0070000c02c030080a0480070000b00c020141f078007
  | 7, 4, 4 => 0xc02c037280e0480070000c02c032180e0480870000c0f4030080e049c970000c00c02038127203c70000c02c030080e71c007000ca00c0203812078007000170300b00c02004127001c603c0b00c020380070000c02c030086a2646970000c02c310080e264007000175400c02c020381270000c1a00b0080e2640070000b0080e014230780070000c02c060081207c0070000b09802038127140070014802c030080e264007
  | 7, 4, 5 => 0xc02c500081a0240070000c13803008280480070000c01c030080e0240070000c02c03009cd0480070300b00c020382d0240080001702c030081207c1e70000b00c02038127300070000b00c020393b0780070000c02caf0085504800700030084030080e2640070000c02d5c0080e2640070000c02c030081272c0070000b00c02038990780070000c00c02038980580070000c208440080e024007000170300b00c02038db7
  | 7, 4, 6 => 0xc674030080e0480070000c00c0e024160002c70000c02c0326c1207c007000170300b00c0239c1270000c02c030099a0480070000c02c030080e73c0070001702c020381208c1e70000c02c310082b048007000000300b00c0e0400060000c02c030080e5dc0070000c2800b00c020380070300b738030080e048008000170300b00c0e0245470000c00c02038200580070000c0e8030080e2300070002702c260080e014007
  | 7, 4, 7 => 0xb00c02038590780070000c02c03008010240070000c02c030080e40c0070000c02c0300828048007000170308d00d0003812700017030030080e0241670000c02c9b0381208c0070001502c03008140240070000c1a03d0080e0480070000c02c03008110240070000b00c020ac120780070000c190030082d0480070000c01c03008140480070000c02c030080e7400070000c3003d00c020383c70000c02c03038b8150007
  | 7, 4, 8 => 0x2702dd70080e0480070001502c03008127580070000c02c9500c1207c0070000c02c060080e0140070000c75403008510480070000c7500b00c020380070000c02c0374c020380070000c2b40b00c0207c0070006400c02144120780070001709c0b098020381270000c02c030481007c0070000c02dd200c0e0400070000c02cbd00c0e1500070000c00cb5008120580070000c02c03038096840070000c02c030080e744007
  | 7, 4, 9 => 0xc0840300801048007000170300b00c02038f170000b77402038127700070000c02c0e0481008c007000170300b00c02039db70000c00c0e230540580070000c02c030080e265da7000d10300b00c0e0240070000b00c020241f0780070000c02c030080e68c0070000c02c0300812765d87000170300b00c020381070000c02c1d00c020380970000b00c020380d0780070003602c030081207c0070000c2a80b00cb5008007
  | 7, 4, 10 => 0x2100c0203812788007000270303a0080e0480070000b0080e024230780070000c02c030080e784007000e002c030080e0780070000b00c021a812078697000170300b00c02039e070001702c030080e0141e70000b0c402038120780070006802c02038120780070000c2340b00c850380070000c02c030080e77c0070000c02c600600e0480070000c02c030081f20c007000170300b00c02039de70000c02c030080e600007
  | 7, 4, 11 => 0xc02cac00c0e0400071180c02c030080e0240080000c02c030088b07c0070000c0b80b0fc03038007000170300b018020381270000c0e8030081207c0070000b57002038120780070000c02c03009081e80070000c02c032d4022640070000c1dc0b00c0e2640070001502c8700c020480070000c02c030080e794007001e478c0b00c02038127
  | 8, 0, 0 => 0xc02d2600c020481f0020000300b00c02039e7048008000000300b0081207c23001c0005c0c02c030080e0240080000c2340b00c02038990020000300b00c02039e60480080002702c030080e0481e0020000300b00c0203812001da80000c02cbd00c02038120020000300b00c0203812444008000150300b00c020388c0020000300b00c0269c0e0480080000c02c030080e0498600200002c030080e068120780080000c02c2100c020388c0020000300b0080e0485408c008
  | 8, 0, 1 => 0xb00c0203812078001a6000030030080e048167b8008000330300b00c02038050020003d00b00c02038120780080000c00ded0080e048160020000303d02c030080e0480080000c02c030080e14405002000000170300b00c020388c70000c02c030080e2301f0020000300b00c027b00e0480080000b00c020381208c1e0020000300b00deb0080e0480080000c02c03009ea038120020000300b00c02038127a40080000c02c037a002038120020000300b00c0203812698008
  | 8, 0, 2 => 0xc02c030080e049c80020000000c17c0b00c020480070000b140030080e0481e0020007c00c02c030080e048008000000300b00c0217812001c007180c2a80b00c020380080000c02c030080e6f8120020000300b00c860080e0480080000c02c03009080481f0020000300b00c02039ef048008000000300b00c1803812001c00030aa02c037b402038008000270300b00c02038980020000300b3e8030080e048008000000300b00c0e04854001c000300b00c0203828048008
  | 8, 0, 3 => 0x300b00c02038b9001c000300b00ded0080e264008000330300b00c02038c600200005c0c02c030080e1441280000c02c0303899048100020000300b74803038121500080000c02c2100c020481f0020000300b180030080e23000800000030030080e04816001c00031f202c030080e0480080000c02c03008127641f0020000300b0fc030080e0480080000c02c024200e048230020000300b00df10080e0480080000c2343d00c02038120020006fc0c02c030080e048008
  | 8, 0, 4 => 0xc748030080e048160020000000c328030080e0480070000c2a80b00c022140e0020000000c02c020380508c0070000c00c0203812058000b20000300b00c0203812001f480000c02c030080e7cc1200200005c0c02c030080e0485480000c02c030080e048001f20000540c02c030081207c0080000c02c030080e0496f0020000000c2a80b00c020380070000b00c023040e0481e0020000000c02c030080507c007000170cc0c02c030080e04a0000300b00c0203812248008
  | 8, 0, 5 => 0xc02c3f00c86038120020000300b00c020388c0003c8000000300b00c020393b001c00030aa02c030081207c008000000300b00c0203899001c00030aa02dd200c020380080000c1900b00c020388c0020000300b018030080e0480080000c02c030080e048002ba0002340b00c02038120780080000c2a80b00c02038000b2000030c00f40b00c020380080000c02c030080e048001320000300b00c02038127d40080000c2a80f02c030080e0020000540c02c020381208c008
  | 8, 0, 6 => 0x330300b00c02038090020007e00c02c030080e0480080000c02c030080e144090020000300b00c02038990002c80000c02c030080e0494e0020003440c02c030080e0480080000005c0c02c020381208dc000300b0080e0481f08c0080000c02c03009f7038120020000300b0fc030080e3300080000c02c030080e2c412002000030aa02c020381208c0080000c02c030080e049f60020000300b18002038120007e80000c02c030080e049a1002000000170300b00c020481f7
  | 8, 0, 7 => 0x170300b00c024200e04a0000000c02c030080e1640070000c02c0300814144120020000300b0080e2641208c0080000c02c030080e7e41200200005c0c78c0b00c02038128000150306402c03008120020000540c02c030080e0140080000c02c6000c020481f002000030aa02c030080e1e8008000300300b00c0e048540020000000c02c030082b0480070000c02c2100c02038050020000312e02c030081207c0080000c02c03008990481f0020000300b748030080e264008
  | 8, 0, 8 => 0xc02dfc00c0203812002000031fb02c030080e0480080015e05c0c02c030080e04a0000300b00c02038127000080000c3000b00c02038120020000300b0180203814048008000000300b00c020241f001c000300b00c026480e048008001fa0300b00c02038120020000c00c00c0203812058008000000300b00c020380d001c000305f02c030080e0480080000b00ded0080e0481e0020000300b180020381208c0080000c02c030085e038120020000000c1900300851048007
  | 8, 0, 9 => 0xc20300b00c020388c00200005c150300b00c020381280000c02c030081207c000f20000000c02c020380908c0070000c02c032bc0e048540020007900c02c030080e048008000000300b00c021a8121a5c00000170300b00c02038057000000300b0c40203812001c000306402c030081207c0080000c02c030080e0141f0020000000c1a00b0080e048007000005200b00c0203812001c000300b2b0030080e26400800030030aa02c030080e00200005c0c02c2100c02038128
  | 8, 0, 10 => 0xc02c030080e2301e0020003080c02c033040e0480080000002c030080e2c41e001c00030032bc0203812058008001fe05c0c02c030080e04a00005c0c02d5d00c02038128000300300b00c02038990020000300b00c020388c0580080000c02c03008ce038120020000306402c020381208c008000000c02100c0203812001c007f40c02c030080e048008000000300b5700203812001c000000b00c0203812078007000270304e00c02038120020000300b00c021a80e048008
  | 8, 0, 11 => 0xb00c0203812079050020000300b2c0030080e048008000170300b00c0e048540020000300b00c020381250c0080000c02c032bc021a81200200002dd200c02038120780080000c02c030080e049b300200009c0c02c030080e0480080000c02c030080e0508c00200002c030080e0481e0002c80000c2a80b00caf0080e00200005c0c02c030080e0481f8000170300b00c023400e04a0000300b00dff0080e0480080000c02c6000c020380500200005c0c2a80b00c02038128
  | 8, 0, 12 => 0x17030030080e048160020000306402c030080e0140080000c02c030080e0ac120020000300b00caf0080e2640080000c02c030080e804120020003080c02c030080e22c0080000c02c032bc02068120020000540c02c030080e024008000170300b00c020389904a0003080c2340b00c0e0480080000c02c3f11002038120020000300b800030080e0480080000c02c030080e048003620000300b084030080e0240080000c3b0aa02c030080e0020000000c02c0325c02038007
  | 8, 0, 13 => 0x150300b00c02050120020003080c02c030081207c0080000c02c030080e0493e0020000306400c020385104800800017030aa02c030080e00200080c0c02c030080e0480080000c02c030081207d2d0020000000c02c03038090002c70000c2a80b00c02038d30020000300b108030080e0480080000c02c030080e014000f20000300b00c0203812000698000b20300b00c02038990020000307200c0203812000698000170300b180030080e04a0000300b00c0203812002028
  | 8, 0, 14 => 0xc02c030080e818120020000300b00c02038f10480080000c02c9500c02038120020000300b00dab0080e048008000000300b00cb500812001c000000c1dc0b00c0e048007000c20300b0080e048230020000300b00e050080e0480080000c02c030081207c160020000300b00c0203812000f380000005c0c02c030080e025c000300b00c020380907c0080000c02c5000c02038120020000300b074030080e0480080000c02c03098020388c0020008100c02c030080e048008
  | 8, 0, 15 => 0xc02c03008b30481f0020000300b820030080e048008000000300b00c0e23054001c000300b00c020501207c0080003002c030080e0481e0020006700c02c030080e048008000170300b00c02038120f20000303d02c030080e2300080000c02c030081207c1e00200005c0c02c030080e2640080000c02c030080e049e20020000300b00c021a80e048698000170306402c030080e04a0000300b00c0e0485481c008000000300b00c02038b8001c000307202c030080e048008
  | 8, 1, 0 => 0xc20300b00c02038050020000300b00e0d0080e0480080020c0300b00c02038120020000300b00c440080e2300080000c02c02038b3048230020000000c00c020388c0580070000c02c3f00c020388c00200082c0c02c030080e0480080000c2340b00c02038120020000300b0080e0501208c0080000c00c020381205a0a0020000300b180030080e0240080000c02c0382402038120020000300b00c860080e230008000000300b2f4030080e001c000300b0080e04823078008
  | 8, 1, 1 => 0xc02c030080e230001320000300b00c0279c1207c0080000c02c030080e048002da0000000c02c030080e2440070000c02c030080e024000f20000c00c02c030080e0800080000c02c0383802038120020000300b00c02038050580080000c02c3f00cc1038120020000300b00c260081207c0080000c1900b00c02038090020000cc0c02c03038121500080000b00caf0080e0481e0020000300b00c0e144121500080000c02c6000c020281200200009c0c02c260080e048008
  | 8, 1, 2 => 0xc2b40b00c02038120020000300b0fc020381a048008000000304e00c0203812001c000000c02c030080e248007000000300b00c0e26410001c000000c02c030481f1500070000c2340b0fc030381200200005cc20300b00c0203812800033030aa02c030080e002000030030080e04854058008000000300b18002038121f9c000303d02c030081207c0080000c02c030080e050050020000cc0c00c02038120580080000c02c030080e0141e0020000000c00c020381620c007
  | 8, 1, 3 => 0x170300b00c020381207a00083c0c02c030080e048008000c30300b00c02038120020000000c02c0e0485408c0070000c02c032d4020381200200009c0c02c3f0080e048008001c60300b00c02038120020000300b00c860081207c008000170300b00c020381205a0000303d02c020381208c0080000c02c030080e048f700200005c0b00c02038120780080000c2a80b00c02038540020000300b00c02038124a00080000c02c030080e049ee0020000300b0080e048237a4008
  | 8, 1, 4 => 0xc02c3f0080e0482300200005c0c02c030080e2cc1280000c3980b00c02038120020000000c2a80b00c0207c007000000300b00caf2cc12001c000300b00c0203899150008000000307200c0203812001c0005c0c02c030080e0501280000c02c860080e048230020000300b00c440081207c008001140300b00c02038120020000cc0c02c030080e26400800000030030081207c16001c000300b0fc030081207c0080000c02c0300a10038120020000300b00c0203851264008
  | 8, 1, 5 => 0xc02c2100c0e048540020000000c02c030089907c0070000c0f40b00c02038050020000321102c030080e0480080000c02c030080e3c4001a60000300b00c020481f0004c80000c02c0303812150005ca0000300f02c030080e048008000c20300b00c02038090020000000c02c030080e2c400700000030aa02c0203823001c000308202c030080e2300080000c02c034200e0485400200002c030080e0481e00185800000030020381208c16001c000300b00c260080e014008
  | 8, 1, 6 => 0xc2a80b00c024200e0020000000b00c020388c078007000150300b00c0e048540020000d80c02c030080e048008000003080b00cc103812001c000300b00c02038120012c80000c02c020381208c001320000300b00c02038125ec008000000300b00c0e01454001c000300b00c02038993f40080000c02c0384c02038120020000300300908038120580080000c02c030086a0388c0020000300b848030080e0480080000c02c0300851048001a60000300b00c0203809058008
  | 8, 1, 7 => 0xc02c030080e0b4120020000300b00c440080e01400800000030030080e01416001c000300b0fc030080e0140080000c02c03009000481f0020000300b00c020381a230008000c20cc0b00c02038120020000300b00c020481f53800800000030821100203812001c000300b00c02038140240080000c02dd700c02038120020000300b00c860080e0140080000c02c030080e230001fa0000000c02c020389908c0070000c02c030080e0241e00200005c0c02c0309802038128
  | 8, 1, 8 => 0xc02cac00c02038120020000300b00c0e0481f1500080000c02c0300908038990020000300b00c0203812001d880000c02c030080e049d60020000000c02c500081a0480070000c2a80b00c0e048540020000300b00c86038120002c80000c02c030080e1e81200200009c0c02c030080e230008000000300700c0203812001c000308a2a80b00c02038008000170303d02c030080e04a0000300b00c0e0485485000800015030030080e048160020000000c3000b00c02038007
  | 8, 1, 9 => 0x300b00c023380e001c000308202c030081207c0080000c02c030080e014001320000000c02c03008110480070000c2a8030080e0481600200085c0c02c030080e0480080000b00c02038121501e0020000300b00c0203a16048008000170300b00c02039be04a00005c0c02c0321802038128000270308202c02038120020000cc0b00c0203812078008002150300b00c020381200200002c030080e1441207800800015030aa02c030080e002000000170300b00c0e048547
  | 8, 1, 10 => 0xc02c030080e230001a60000000c02c03008010480070000c02c0309802038090020000300b21c030080e048008000300300b00c020381200200005c0c02c03110020381280000c02c030080e04a1800200000017030030080e0481670000c02c03458020381200200005c0c02c3f00c020381280000c00c020381207c160020000300b00c0e26412150008001bf05c0c02c030080e04a0000001502c03008140480070000c02c030080e230230020000300b084030080e264008
  | 8, 1, 11 => 0xc00c0203899048160020000000b00c020481f0780070000c10c0b00c02038120020000300b140030080e230008000000300b074030080e049c0002ddd00c0203812078008000270300b0080e048001fa0000300b00c021a81207c0080000c02c03008960481f0020000300b00e1a0080e0480080000c02c0300a190381200200000017030aa02c030080e70000c02c6000c0e04854002000030aa02c030080e07c0080000c02c032bc0e2cc120020000540c02c030080e264008
  | 8, 1, 12 => 0xc02c0321802038090020000300b654030080e0480080000005c0c02c030080e265c000000c02c03008e70480070000c02c030080e2641f0020000000b0080e048230780070000c02c030081a0481f0020000306000c02038120580080000c02c030080e2651c0020000000c02c0303809150007000170300b00c0203812132000030aa02c030080e2640080000c02c021a80e048230020000300b00c020481f0007e80000c0f40b00c0203809002000030030080e0481686c008
  | 8, 1, 13 => 0x308d00d0003812001c000000c00c02038090580070000c02c3f00c020380900200005c0c02c0366c02038128000460300b00c02038120020002c80c02c030080e0480080000c02c030080e04a1e0020000540c02c03008120006980000c02c0303812150000f20000300b874030080e0480080000c0f42100c02038120020000321c02c030080e048008000270300b00c020481f0020000306402c03038121500080000c02c032bc0203812002000030aa02c6000c02038008
  | 8, 1, 14 => 0xc02c031bc02038120020000300b00c020481f08c0080000c02c6000c02038990020000319102c030080e0480080000c190030080e0481600200005c0c02c0300900038128000150300b14003008120020000300b00c0287c0e0480080000009c0b0980203812001c0002c0300908038120780080000c2080b00c02038050020000308d02c030080e230008000270300b0080e04823002000344170300b00c020381280000c02c031100203809002000030ec02c030080e048008
  | 8, 1, 15 => 0xc02c030080e024001320008800c02c030080e048008000170300b00c020381200200009c0c02c500080e0480080000c02c030080e049c500200002c2100c02038120780080000c02c030080e048d30020000306402c030086a0480080000c02c030086a038050020000000c02c030080e3c40070000c02c030081207c001a6000030642a80b00c02038008000330303d02c030080e04a0000300b140020381a048008000000300b00c0203810001c003d00c02c030081207c008
  | 8, 2, 0 => 0xc02c030080e264590020000306402c030080e264008000000300b0180203812001c000300b00c020381a014008000300300b00c020041200200005c0c2080b00c020381280001502c030080e050120020000300b00c020440e0480080000c02c5000c020481f0020000300b0080e048230006980000c8840b00c02038120020000540b00c02038120780080000c02c020381208c0080a0000300b00c02038050007e8000f40300b0080e048230020000000b00c0203805078007
  | 8, 2, 1 => 0xc20300b00c0e048540020000001702c030080e0481e70000c02e2300c020381200200002c030080e0481f0780080000c02c030080e048006160000cc0b00c02038120004c8000aa02c030080e0481e00200005c0c02c030086a038128000170300b00c022580e04a000790170300b00c02038128002220300b00c020381200200009c0c02c030080e0140080000c02c03008c10481f0020000300b140020381208c0080000c02c030080e264000f20000300b00c0203801048008
  | 8, 2, 2 => 0xc02c030080e04a070020000300b00c0203812000088000000300b00c9b03812001c000300b00c0239c0e0480080000c02c030080e0142300200005c0c02c030080e0681280014f0300b00c020381200200002c030080e0481e6f0008000330300b00c02038121320000300b00c0e048540580080000c2340b00c020481f002000030030080e048160022680000c02c030080e8941200200005c0c02c030080e0487e80000c02c023040e048230020008900c02c030080e048008
  | 8, 2, 3 => 0xc02c033ac02038120020000300b140030080e0140080000c89c0b00c02038120020000303d00c02038120003c8000c2030aa02c030080e00200002c6000c02038120780080000c02c030381404854002000030640f4030080e0480080000c2080b00c02038090020000308d02c020381208c0080000c02c03038121501e00200005c270300b00c020381280000c02c032bc02038db0020003080c00c02038120580080000c02c030080e014001a600002c030080e26412078008
  | 8, 2, 4 => 0xc20300b00c02038990020000300b00c02038090007e8000170300b00c02038121a6000030aa02c030080e0780080000c00c0203814048160020000000b00c02038090780070000b00dbd0080e0481e00200005cf40300b00c02038128000000d80b00c0203812001c0005c0c02c030080e0482380000c00c02038120581e0020000000c02c9500c0e0480070000c02c030086a038090020000300b00c020387304800800000030ad02c030080e001c000000c02c0303812040007
  | 8, 2, 5 => 0xc02c030980e0485400200009c0c02c030080e024008000170300b140030080e04a0000300b00c02038990580080000c2a80b00c02038b30020000300b00ded0081207c0080000c02c030080e048e300200002c030080e0481e0003c80000c7540b00c02038120020000300b00c021a8140480080000c02c030080e068090020000300b0086a038550480080006402c030080e0481e0020000cc0c02c030080e0480080000c2a80b00c0203814002000030030080e2cc12058008
  | 8, 2, 6 => 0xc02c032bc02144120020000300b774030080e0480080019c05c0c02c030080e04a0000000c03c0b00c020380070000c02c6600c02038120020000000c02c032180e0482c70000c02c030080e0509900200005c0c02c03008c1038128000000300b00c022140e001c000300b00c020501a0480080000c02ded0080e048230020000300b00c02038128a00080000c02c030080e2641e0020000000c0e8030080e0480070000c02c0306002038120020000308d02c030080e014008
  | 8, 2, 7 => 0xc02d2600c02038120020000322902c030080e048008000000300b0080e04823001c000300b00c8603812150008000170308d02c030080e04a0000000c02c3f2580e0480070000c02d5c00c020381200200009c3302c030080e0480080000c02c030080e024001a60000300b00c020380908c008000170300b00c02038ed0020004180b00c0203812078008000000300b00c020481f001c000300b00c02038b32640080000c2340b00c0e048000b20000303d02c0303812150008
  | 8, 2, 8 => 0xc02c020381208c000b200003003218020381205800800000030aa02c0303854001c00031e302c030080e0480080000c02c030980203899002000030aa0f40b00c020380080000c02c031100e048540020000000c00c0e048540580070000c02c3f00c0e048540020000300b748030081207c0080000c02c0321802038c70020000300b140030080e024008000000300b1080203812001c000300b00c020481f0002c8000300300b00c020388c0020000303d00c0203812058008
  | 8, 2, 9 => 0x300b00c0e26454001c0002c030080e0481e7700080000c2280b00c02038120020000300b00caf0080e23000800000030aa00c0203816001c00030aa02c3f00c020380080000c02c0303812150001320000300b00c02038127640080015e0300b00c02038120020000303d02c030080e2640080000b00c02038120581e0020000300b00c02038120017280000c0fc030080e04816002000030aa02c0321802038008000c202c030080e0481e0020000300b748020381208c008
  | 8, 2, 10 => 0xc02c030099f038120020000300b0fc030080e2640080000c02c030080e0480058e00002c030080e2cc120780080000c00c0203812058001320000300b00c0203a2b0480080000c02c0303812151f600200002c030080e050120780080000c02c0321802038990020000000c02c4700c02048007000170300b00ded0080e04a00009c0c02c0300828048008000150300b00c02038120020000300b00c020481f001d880022a0300b00c02038120020000308d02c030080e024008
  | 8, 2, 11 => 0x150300b00caf0081200200002c030080e04986078008000170300b00c020388c002000000170300b00c020381270000c02c030080e0481f0020000300b00c0203812470008000300300b00c020481f0020000300b00c02038992480080000c02c030080e2e4120020007f80c02c030080e0480080000c02e2c00c02038120020000303d02c030082b0480080000c2a80b00c02038001320000300b00c440080e2640080000c02c030080e2e4001320000000c00c0203899058007
  | 8, 2, 12 => 0xc02c6000c02038120020000300b00c02038120005780000c02c0361002038120020000303d02c310080e048008000170300b748030080e04a0000312e02c030080e0480080000c02c030080e4ec120020000308202c0303812150008000170300b00c02038120b20000300b00c020381286c0080000b00c260080e0481e0020000322d02c030080e0480080000c02c030080e264001320000c00c02c020381208c008000150300b00c020383800200002c03009a703812078008
  | 8, 2, 13 => 0x340300b00c02038120020000300b00dbd0080e0480080000c02c0303812150001fa0000300b00c024000e2640080000c02caf0080e048230020000000b00c0e048540780070000c02c020381208d8b0020000000c02c030080e34c0070000c02c031a80e048540020000f40b00c02038120780080022e0300b00c02038120020000003302c030080e0484c7000000307602c030080e001c000300b00caf0081207c008000150300700c020381200200002c030080e0481e698008
  | 8, 2, 14 => 0x270300b00c0e048540020000300b11c030080e0480080000000c02038120581e001c0002c3f00c02038120780080000c02c030080e048590020000306402c030080e0480080000c02c0300931038120020270303d02c030080e0480090000c02c030080e048008be000030030086a038120580080000c02c030381a048540020000c00c02c030080e0140080000c7ecaa02c030080e00200002c0321802038120780080000c300aa02c030080e0020000300b0080e04823878008
  | 8, 2, 15 => 0x330300b00c9b0381200200009c0c00c02038120580080000c02c0303812152310020000300b00c0203812002308000170300b0080e048230020000000c02c030080e3940070000c3000b00c02038990020000308202c030080e2640080000c02c030099203899002000000aa02c030080e078007000000300b00c0202812001c0005c0c02c030081207c008000000300b0080e15412001c00030aa02c030086a038008000000303d00c02038120f1c0002c031100203812078008
  | 8, 3, 0 => 0x330300b00c020388c0020000300b00e330080e0480080000c02c0303812150001a600009c0c2a80b00c020380080000c02c030080e1448c0020000310602c030080e0480080000b00c0203812078001320000300b00c0203a320480080000c02c030086a038990020003d00c02c03038121500080000c02c032bc02038050020000307702c030080e0480080000c02c0300896038990020000300b00c0e0485408c0080000c02c030080e0480072600005c300300b00c02038128
  | 8, 3, 1 => 0x300b00c020383e001c003d00c2a80b00c020380080000c2083d00c02038120020000300b00c0203812002268000270300b00c0203899002000000000300b00c0e0400060000c00c0203812058001a600053c0c02c030081207c0080000b00c02038b10481e0020003d00c00c02038120580080000c02c5000c0e048540020000300b00c020381a2640080000c02e3400c02038120020000300b00c02038990007e8000000300b0fc0303809001c000000b00c0203899078007
  | 8, 3, 2 => 0x300b00c020a012001c003080c02c030080e0480080000c02e3600c02038120020000305000c02038120580080000c2340b00c02038bb002000000170300b00c02038ed7000000302e02c030080e001c000300b00c021a812000698000000300b00c022301f001c000300b00c02038992ac008000170300b00c0203805002000030aa02c030080e000698002350300b00c020381200200002c030090003812078008000170300b00caf0080e04a0000000c02c030080e3f0007
  | 8, 3, 3 => 0xc02c030080e264001a60000300b00c02068120006980000c2340b00c0e048540020000323802c030080e0480080000c00c023040e048160020003d00c02c030080e2640080000c02c030081207d25002000030aa02c030080e000f380000c02c5000c021a8120020000000c02c020388c08c0070000c02c030080e264230020005200c02c030080e0480080000c2a80b140030080e0020000300b00ceb0081207c008002370300b00c02038120020000c00c02c030080e024008
  | 8, 3, 4 => 0xc02c030080e264100020000300b00c020481f1500080000c02c030080e2c41e00200002c030086a038120780080000c234030080e04816002000030ca02c030080e0480080000b00c022580e0481e0020000300b00c020380a0480080000c02c5000c02038990020000cc0c02c030081207c0080000c02c03008510481f0020000300b00c0203814048008000300302100c02038120020000300b00c02038120780080000c2a80b00c023040e0020002080b00c0203812078008
  | 8, 3, 5 => 0x300b00c0203912001c000300b00c023040e2640080000b00c0203812078001fa0000000c02c0303891150007000330300b0080e048230020000308d2a80b00c020380080000c02c030080e2e0120020000300b00c020481f3a80080000c02c3f18002038120020000300b00dab0080e264008002390300b00c02038120020000300b00caf0080e024008
  | 9, 0, 0 => 0x300b00c02038120007e80000b00c02038120780070300b00c021a80e0480080300b00c022580e0480080308202c030080e0480080300b00c024000e0480080000c02c030080e2640070300b00c02038120004c80000c2a80b00c020380070300b00c440080e0480080000c00c02038120580070300b0fc030080e0480080300b00c860080e0480080000c02c03038121500070303d02c030080e0480080300b00c260080e048008
  | 9, 0, 1 => 0xc02c030080e23000705c0c02c030080e0480080300b00caf0080e0480080c00c02c030080e0480080300b748030080e0480080300b00c02038120002c80000c02c030080e0480070300b00ded0080e0480080308d02c030080e0480080300b00c023040e0480080300b140030080e0480080300b00c02038120006983d00c02c030080e0480080300b00c020381208c00809c0c02c030080e0480080300b00c020381a048008
  | 9, 0, 2 => 0x306402c030080e0480080000c02c030080e0240070300b180030080e0480080300b00c0203899048008000170300b00c020381270300b00c020381207c008030aa02c030080e0480080540c02c030080e0480080000c02c030080e0140070300b084030080e0480080300b00c024200e0480080000c02c020381208c0070000c02c030081207c0070300b00c02038121500080cc0c02c030080e0480080300b00c0203851048008
  | 9, 0, 3 => 0x300b00c02038b30480080300b00c02038140480080300b00c02038120780080300b00c02038120580083080c02c030080e0480080300b00c02038120003c8
  | 10, 0, 0 => 0xc02c030080e048007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0xfc00000000000000fc3c0000000000003ffff8f8fff0000fffc0f00000000e700e600000000000000000000000000000000000000000000003fffc000fff0000fffc000000003f003f00fc0ffc0ff03f00fc00038f838f8000fc3c00000fffffffc0000000000000000000
  | 0, 1 => 0xf00000000e700e600000000000000fc0fc38f838f8000fc3cf8f38fffffffc0000000e00e300e6036ff000003fffffff00000000000000fff0000000000fffffff0000000fc0fc38f800000000000f8f00000000000000000e00e300e6036000000000000000000000000000
  | 0, 2 => 0x3fffffffffffffffffffff000ffffffffff0000000ffffffffc0fc3fffffff000fc3cf8f38000000038f838f8000000000000ff03f03f8f8070700003c3f8f07f0e38e300e700e6e38e332e6cb600fc0fc38f838f8000fc3cf8f38000000000000000e00e300e6036
  | 0, 3 => 0xff03f03c707c707fff03c3070c700fffffc0000000fffffffffffffffffffc0000000000000000000000000000000000fc0ffc0e6036fffc0fc0707c707000fc3cf8f38000000038f800000000000f8f0000fc0fc0000000000000000000000000003f003f00fc0ffc0ff03f
  | 0, 4 => 0xff000003ffffffffff0000fffc000000003fffc000000000000000000000038f838f80000000f8f00ff0000000e700e6000000000000fffffffc0003fff000ffff0003f00fc0fc00e000e0000fc3ce0c30000000000000000000000000000f0e380000e700e6e38e33200000
  | 0, 5 => 0xff000000000000000000000000000fff0000000000fffffffe6036fffffffc0000000000fc3c0000000000000000000000000000000000fc0fc00000000000fc3c00000fffffffffffffff1ff1cff19fc900fffffffffc000000ffff0003f000000038f838f80000000f8f00
  | 0, 6 => 0xfffffffc0003fff000ffff0003fff000003fffffff000000000000000000000000000e00e300e6036fffc0003fffffff000fc3c00000fffffffffffffff000000000000ff0000000000000e00e300e6036000000000000000fff000000000fffff003ffffffffffffff00000
  | 0, 7 => 0x3fffff00fffffc0ffffffffffffc0e700e6000000000000fffffffc0000000fffffff0000000fff000000000000000000000000fffffff18ff19ffffffffffff00fff0000000000fffffff0000000fff003fffffff0000000ffffff0e00e000e700e6000e030e0c30
  | 0, 8 => 0xfc0fc3ffff8f8000fc3cf8f38ff000003fffffff0000000f8f0000fffffff003f0003f003f00fc0000000000000000fff000000000000000038f838f800000000000000000003fffc000fff0000fffc0000000000000000fc0ffc0ff03f00fff0000000000fffffff00000
  | 0, 9 => 0xfff000000000fffffffc0e700e6000000000000ff000000000000000000000000000fffffffffffff000000000000fffffffff0000fffc0003fff000000000000000000e38e300e6036000000000000000fffe300e6036
  | 0, 10 => 0xfc0fc00000000000000000000000000000000000e00e300e6036000000038f800000000000f8f00fffffffc0ffc0ff03f003f00fc0000000000000000e00e300e6036000000000e70000fff0000e6c8000fc00000000000000fc3c0000000fc0fc3ffff8f8ffffc3cffff8
  | 0, 11 => 0xfc0fc38f838f8000fc3cf8f3800ffffc38f838f8000fc3cf8f38000000000000000e00e300e6036ff000ffc0ffc0fffc0ffc000fc000000ffc00000000000000fffff00fc0e038f838f8000fc3ce0c30ff0000000e700e6000000000000fffc003c707c707000fc3c070c7
  | 0, 12 => 0xe6036ff000000000000000000000000000fc0fc0707c707fff03c3070c700ffffc38f838f8ffffffff8f38ff03f03f807f80703ffc03f80f800000003fffffff1ff1cff19fc9fffffffc0000000000000000000fffffffffffc000fff0000fffc0
  | 0, 13 => 0x3ff83ff8000000000000000000000000000e00e300e6036000000000003fff000ffff0003ff0fc0e000e700e6000fc3ce0c3000fc0fc00000000000fc3c00000ffffffff8f838f8000fc3cf8f3800fc0fc0000000000000000000000000003fffc000fff0000fffc0
  | 0, 14 => 0x3f003f00fc0ffc0ff03ff0fff0000e700e6fffffff00000fffff0000e700e6fffffff00000000000000ffc0ff03f003f00fc0ffffffff8f800000000000f8f0000ffffc00000000fffffff000000003f03f8f838f8fff03c3070c7ff03f03f8f838f8000fc3cf8f38
  | 0, 15 => 0xff0000000000000000000000000000000000000000000000000000ff0000000000000ffffffffffff00fc0fc00000000000000000000f00000038ff38fe00000000000000fc0e000e000e0000fc3ce0c3000fc0fc38f800e0000e030f8f30f00000000e700e6000000000000
  | 1, 0 => 0x3ffff8f8000000000000fffffffff003f00fc0ffc0ff03f000000000000000fc0ffc0e603600fffffc0000000fffffffffffff0000e300e700e60000000e6cb600fff003fffc000ffffffffffc0fffffffc0000000000000000000000000038ff0000e380000fef80
  | 1, 1 => 0xfffffc0000000fffffffffffffffffffc0e700e6038003200c8000fff003f003f00fffffffff03f0f1c71cff18ff191c71ccd19349f00000000e700e6e00e300e6036f0fffff38ff38feffffffffefbe00fc0fc38f80000000fc3cf8f00000000000000000fffe300e6036
  | 1, 2 => 0xf0e38e300e700e6ff8fff2e6cb600000003f000000fc00000ff00000000003f003f00fffffc0ff03ff0fffe300e700e6e38e332e6cb6ff03f03c707fffffffffff070ff00000003f18ff191c71ccd19349fffffffc0ffc0ffe3fe33fe6ff6fffffffc0ffc0ff000003f00fc0
  | 1, 3 => 0xf0fffffc0e700e6e3fe33fe6ff60ffff003f18ff19fffffff00000f0fc0fc00e700e600000000000000000000000000000000000000000000003f003f00000000000000f0ff8ff00e700e6e38ff3ee6cb6fffffffc0e700e6e38e332e6cb6f00000000e700e6e380000e6c80
  | 1, 4 => 0xf0071cff18ff191c700c119349f00000000e700e600000000000000fc0fc0000000000000000000000fc0fc3fffffff000fc3cf8f38f0e38e300e700e6fffe332ffff6ff03f000707c707fff03c300000f0e38e300e700e6e38e332e6cb6fffffffc0e700e6e38e332e6cb6
  | 1, 5 => 0xfc0fc3ff83ff8fc0fffcfff3ff0e38e300000000000000000000f0e38e300e700e6e38e332e6cb6fffffffffffc0e6fffe332ffff6000000000e70000e380000e6c80f0fffe300e700e6fffffffe6cb600000003f18ff001c71cc019349ff000fc3fffffff0000000f8f38
  | 1, 6 => 0xe70000e38e300e6cb6ff000000000000000000000000000fc0fc3ff83ff8000fc3cf8f38000000000000000fc0ffc0ff03f000000038003800000fc00f8038fffffffffffffffe38e332e6cb6f0fffffc0e700e6ffffffffffff00000003fffff00fc0ffc0ff03f
  | 1, 7 => 0xfffffffc0e700e6e38e332e6cb600ffffc00000000fffffff00000f0e38e300e700e6fffe332e6cb6fffffffc0ffc0ff00000000000000e380000000000e38e332e603600fff003f003f00fffffff19009ffe38e300e700e6e38e332e6cb6f0fffe300e700e6e38e332e6cb6
  | 1, 8 => 0xf0e38e300000000e00e300e6036f0e38e300e700e6000000000000ff03f03fffffffffff03c3fffff00fffffc0000000fffffff0003f00fffffffffffffffffffffffffff000003ffffffffc0ffc0ff03f00000003f003f00000000000000fffffffc0e700e6fffffffe6cb6
  | 1, 9 => 0xf0fffe300e700e6e3fe33fe6cb6f0ff8e300e700e6e38ff3ee6cb6ff03f03c707c707fff03c3070c7000000000e70000e38e300e6cb6f0fffe300e700e6fffffffe6cb600fff0000000000fffffff00000f00000000e700e600000000000000000003f18ff19ffffffffffff
  | 1, 10 => 0xe700e6e38e332e6cb6f00000000e700e6fff000000000ff000ffffffffff0000000fffff000000000000000e00e300e60360f0001cff18ff19000000019349ff000003fffffff0000000fffc000000003fffffffffffffffffff00000003f003f00fc0ffc0ff03f
  | 1, 11 => 0xf000003f18ff191c01cc01900900fc0fc38f83800000fc00f8f38000000038f838f8000fc3cf8f3800fff003f18ff19fffffff1934900e00e000e000e0e00e330e6c3600000003fffc700fff03c0fffc7ff03f03c707c707fff03c3070c700ffffc00000000000000000000
  | 1, 12 => 0xfc0fc38f838f8000fc3cf8f3800fff003f003f00fffffff0000000000003f003f001c01cc019009ff000ffc0e700e60000000e6cb6000000000003fff000ffff0003fff03f03c707c707fff03c3070c7f00000000e700e6fff0000e6c80f0fffffc0e700e6ffffffffffff
  | 1, 13 => 0xffff8ff00e700e6e38e332e6cb6ff00003ffffffff0000000fffff000000000e700e6e38e332e6cb6f0fffe33fe73fe6fffffffffcbfff03f03ff07ff07fffffc3ff0ff000000007000700fc003c007007ffe38e300e700e6e38e332e6cb6ff03f03c707c707fff03c3070c7
  | 1, 14 => 0xff03f03c007c00703f0003000c000fc0fc3fffffff000fc3cfffff0f1c71cff18ff191c71ccd19349ffe38e33fffffffe38e332e6cb6f0fffe30000000000000000000000fffffc0000000fffffffffffff0ff8ff00e700e6e38e332e6cb60f000003f18ff191c7000019340
  | 1, 15 => 0xff000003fffffff000000000000fffffffc707c707fffffff070ff00fff0000000000e38e33200000f0e38e300e700e6e38e332e6cb600000003ff83ff800000000000000fc0fc3ffffff8ffffffcfffff00000003ffffff8fff0000fffc00f0001cff18ff191c71ccd19349
  | 2, 0 => 0xfc0fc3ff83ff8000fc3cf8f3800fffffc0000000ffffffffffff00fff0000000000fffffff0000000fc00038f838f8000fc3cf8038ffe3fe3c0e700e6e38e332e6cb6fffffffc0e700e6e38ff3ee6cb600000003f18ff19000000019349000000000000000fc0ffc000000
  | 2, 1 => 0x1c71cff18ff191c71ccd19349f0ff8ff00e700e6e38e332e6cb600fffffff18ff19fffffffffffff0fc00000e700e6000fc3c0000000ffffff8f838f8000fffff8f3f00000003ffffffffffffffffffff00000000e700e6000000000000f0ff8ff38ff38fee38ff3efefbe
  | 2, 2 => 0xfffffffc0ffc0ff03f003f00fc000000003ff83f00fc0ffc0fff3f00e38e300000000e38e332e6cb6ff03f03ffffffffffffffffffff0f1c71cff18ff190001ccd193490f000003f18ff19000000000000ff00003c707c7070000000070c700000003f18ff19fc7ffcdff37f
  | 2, 3 => 0xfc0fc3ff83ff8000fc3cfff3ffffffffc0e700e6e38e332e6cb6ffe38ffc0ffc0ffe38e332e6ff600fc0fc00e000e0000e030e0c3000fc0e000e000e0fc0fffce6c36000000000000000fffffff00000000000038f800000000000f8f00fffffffc0000000fffffffe6036
  | 2, 4 => 0xf00380300e700e6e38030206086ff03f03ffffc707fff03c3fffc700000000707c000fff0000070c0fffff0000e700e6e38e33200000fffffffc0ffc0ff03f003f00fc0f0e38e300e700e6fffffffe6cb6f00000000e700e6000000000000f0e3fe3c0e700e6fffe3f3e7cf7
  | 2, 5 => 0xffe38e300e700e6e38e332e6cb6fffff03c707c707fffffff070c70003f0000000000fff03c300000f0ff8ff00000000000000000000f00000000e700e6fc0ffc0e603600fc0fc00e000e0e00e330e6c36ff03fffc707c707fff03c3fffff00000000707c707fff03c3070c7
  | 2, 6 => 0xf0fffff00e700e6fffffffe6cb6000000000e700e6fffffffe6cb6fffffffc0000000fc0ffc0e603600fc0fc00000000e00e300e603600fff0000e700e6fffffffe6cb6ff000ffffffffff000000019fc9fffffffff000000fc00000ff000ffe38e300ffc0ffe38e332e6cb6
  | 2, 7 => 0xf0ff8ff00e700e6e38ff3efefbe000000000000000ffffffffffff00fc0fc00000000000fc3cf8f38fffffffc0e700e6fffffffffffff0e38e300e700e6e38e332e6cb600fc0fc38f83fff000fffff8f3ff0e3fe300e700e6fffe3f3e6cb600fc00038f838f8000fc3cf8f00
  | 2, 8 => 0xe00e000e700e6e38e332e6cb60f1c7003f18ff191c71ccd00000fffffffc0e700e6fffe332e6cb600fc0fc38f83ff8000fffcf8f3fff000ffc0ffc0ff000000000fc000000003fffff00fff0000fffff0f00700ff18ff191c71ccd19349fffffffff18ff19000000000000
  | 2, 9 => 0xff03f03fffffffffff03c3070c7ff000000707c707000000000000ff03f03c707c000fff0000070c0ff03f03c0000707fff03c3070c7000000038003800e00ff00fe03eff03f03c707c707fff03c3070c7ff03f03c0000000fff03c300000ff000003fffffff000000000000
  | 2, 10 => 0xf000ffff18ff190000000fffff00000003fffc707fff03c3fffc7f00000000e700e600000000000000fff03c0000000fffffff070c7000000000000000e38e300e6036ff00003c707c707fff03c3070c7ff0000000ffc0ff00000000000000000003ffffffffff0000fffc0
  | 2, 11 => 0xfc0fc38f838f8000fc3cf8f3800fff003fffffffffffffffffff000000000000000fffffff0000000000003fffff00fff0000fffc0fffffe300e700e6fffffffe6cb600fc00000000000000fc3c0000000000003fffc000fff0000fffc000fc0fc38f838f80000000f8f00
  | 2, 12 => 0xfffffffc0e700ffe38e33fe6cb600000003ffffffffffffffffffff0e38e300e700e6e38e332e6cb6000000000000000e00e300e6036ff000000000000000000000000000000003fffff00fff0000fffc0ff03f03c707c707fff03c3070c700ffffc38f838f8000fc3cf8f38
  | 2, 13 => 0xfffffc000000003f003f00fc0000000000e700e6e38e332e6cb6000000000e70000fffffc0e6cb6ff0000000e700e6e380000e6c80fffffffc0e700e60000000e6cb6fffc0fc00e700e6000e030e0c3000fff0000000000fffffffe603600000003f003f00fffffffff03f
  | 2, 14 => 0xffe38ffc0e700e6e38e332e6cb6ff000000707c707fff0000070c000000003fffc000fffe300ffff6ff000000000000000000000000000000003f18ff19000000000000fffffffc0000000000000000000ff0000000e700e6e00e300e6036f00000000e700e6000000000000
  | 2, 15 => 0xfffffffc00000ff000ffff0003fff000003fffffffe00e300e6036f0fff0000e700e6000000000000f0fffe300e700e6fffffffe6cb6ff03f03c000070700003c300007fffffffff003f001c01cc01900900fff0000000000fffffff00000000000000000000fff0000fffc0
  | 3, 0 => 0xfc00000000000e00ff3ce6036fffffffc0000000ffffffffffff00fffffc000000000000000000000000003ff83ff8fc0ffc0ff03f000000038f838f8000fc00f8f3800000003f003f00fffffc0fffffff000003f003f00000000000000f0ff8ff00ff00fee38e33ee6fb6
  | 3, 1 => 0x3f003f00e00e300e603600fffffc0000000ffffffffffff00fc0fc38f838f8e00ff3cfef3e0f1c71cff003f001c01cc019009000000000003f00000ffc00003ff0e38e300e700e6ff8fff2ffcbf000000038f838f8000000000000f0e38e300ffc0e6e3fe332e6ff6
  | 3, 2 => 0xfc0fc3ffffff8000fc3cf8f3800e00e038f838f8000e030f8f3000fc0fc3fffc000fff0000fffc0ff03f03ffffc707fff03c3070c7f0fffe300e700e6000000000000ffffffff8ff38fee38ff3efefbe00000003f003f0000000000000000000003f000000fc0e300ff036
  | 3, 3 => 0xfffffffff003f00000000000000f0fffe300000000fc0ffc0e603600fffffc0000000fffffff0000000000003fffffffffffffffffff00000003fffc000fff0000fffc000ffffff8f838f8000fc3cf8f38000000000000000e00e300e603600000003ffffffffff0000fffff
  | 3, 4 => 0xffffff8f838f8ffffffffffff00fc0fc00000000000fc3cf8f38f0e38ffc0e700e6e38e332fffff0f1c71cff18ff191c71ccd19349f0fffffc0e700e6e38e332e6cb6fffff03c707c707fff03c3070c7fffffffc00000ff000003f0000000fc0fc38003800000fc3cf8038
  | 3, 5 => 0xffe38e300e700e6e38e332e6cb60f1c01c3f18ff190001c0c18308fffffffc0000000000ffff0000000fc0fff8f838f8000fc3cffffffffffffffe73fe6ff8fff2ffcbf00000003f003f00ffffffffffff0f1c71cff18ff1900000000000000fff0000000000fffffff00000
  | 3, 6 => 0x1c01c3f183f181c01ccc19309ff03f03ff07ff07fff03c3070c7fffffe300e700e6e38e332e6cb600000003ffff8f8fff0000fffc0000000000ffc0ff03f003f00fc0fffffffff18ff19000000019349fffffffc00038f8000fc3c00038f00000000e700e6000000000000
  | 3, 7 => 0xfc0fc3fffffffffffffffffff000000038f838f8000fc3cf8f3800fffffff003f00ffffffffffff000000000000000fc0ffc0ff03ffffffffc0000707000ffff0003ff0e38e300e700e6ffffffffffff001c7003f003f001c71ccd19009000000000000000e00e300e6036
  | 3, 8 => 0xf0e38e300ffc0ffe3fe33fe6ff6fffffe33ffffffffffffffe6cb600fffffc0000000000ffff0003fffe3fe3c0e7c0e7e3fe333e6cf600fff0000000000e38e332e6036f00380300070006e38e302e60b600ffffc00000000fffffff000000003f03c0000000fff03c3070c7
  | 3, 9 => 0xf0ff8ff00e700e6e38e332e6cb6ff0000000000000fff00000000000fc0fc38f838f8000fc3c0000000fffffc0000000ffffffffffffff03f03c007c007fff03c3070c700000003f003f00fc0ffc0ff03f00fff000000000000000000000000000003fffffff0000000fffff
  | 3, 10 => 0x3fffff00000000000000fffffffc707c707ffffffffffff00fff0038f838f8fffffff00000fffffffc0e700e6fffffff00000fffffffc0e700e6ff8fff2e6cb6f0e38e33fffc0e6fffe332ffff60ffffffff18ff19ffffffffffff00fff0000000000e00e300e6036
  | 3, 11 => 0xf0fffffc0e700e6e38ffffe6cbff00000000e700e6e38e332e6cb600fffffffffc000ffffffffffff000000000000000fff0000fffc000e380000e700e6e38e332e6cb6ffe38e300000000000000000000fffffffc707c707fff03c3070c7ff03f03c0000000000000000000
  | 3, 12 => 0xffe3fe3c7e7c7e7fffe3f3e7cf700fc00038003800000fc3cf8038f0fffff00e700e6e38e332e6cb6ff000003fffffffffffffffffff00000003fffffff00000000000000000ffc00000000000000fffff0f000003f18ff19000000000000000000000e700e6000000000000
  | 3, 13 => 0xffffffff8f838f8000000000000ff000003fffffff000000000000f0e38e33fe73fe6ff8fff2ffcbff0e38e338ff38fee38e332e6cb600fc0fc3ff838f8fc0fc3cfff38f00000038ff38fe000000000000ff0000000003fff000000000000ff000003fffc000000000000000
  | 3, 14 => 0xfffc0fc38f838f8000fc3cf8f38ff0000000ffc0ff000000000000001c71cc00000001c71ccd19349fffff0000000000000000000000000000038f838f8000fc00f803800ffffc3ffff8f8fffffffffff800fc0fc3f003f00fc0ffc0ff03fffff8ff3fffffffe38ff3efefbe
  | 3, 15 => 0xfc0003f003f00fc0fffcff03ff0e38e33ffffffffffffffffffffffc0fc3fffffff00000000000000fc0fc38f838f8ffffc3cf8f38f0fffe33fffc0e6fffffffffff6fffff003fffffff000000000000ffffffff8003800000fc00f8038ff000003ffffffffff000000000
  | 4, 0 => 0xfc0fc00f800f8000003c00f0000e00e038f800e0000e030f8f30ff000003f003f00fc0ffc0ff03ffffc0fc3fffffffffffc3cffff8ff000003ffffffffffffc0ffffffffffffc0000000000000000000000000038f83800000fc00f8f38f0ff8ff3ffff8fefffff3effffe
  | 4, 1 => 0xffffffc3fffffffffffffff8f38fffffffc0000000fff000000000fffffffffffc000000000000000ffffffffffffffffc0ffc0ff03fffffffffffffffffff0000fffc000000003f003f000000000ff03ff0ff8ff3fff3ffeff8fffefffbf00000003ffff800ffffc00ffff8
  | 4, 2 => 0xffe38e33ffffffffffe332ffff6ff0000038f838f8000000000000ffe38e33fffffffff8fff2ffcbf00fff000000000003f003f0000000fc0fc38f838f8fc0fffcf8f38f0e38e33fffc0e6e38e332e6cb600ffffc3ff83ff8ffffffffff3fff000003f003f00000000000000
  | 4, 3 => 0xf0e38e338ff00e6e38e332fefb600fc0fc000038f8000fc3c00038ff000003fffc000fff0000fffc0ffffffff8f838f8ffffffff8f3800000fc38f838f80000000f8f38ffffffffff83ff8fc0fffcfff3ffffffffc0000000fc0ffc0000000f1c71cc0003f190001ccd00009
  | 4, 4 => 0xfff003fffff00ffffffffffffff000ffc000000000000000000000fc0fc38003800000fc00f8038ff000003ffffffffc0ffc000000ffffffffffff8f8ffffc3cffff8fffff003fffffffffffffffffc000fff0038003800ffffffff8038ff000003ffffffffc00000ff000
  | 4, 5 => 0xfffc0fc3ffffffffc0fffcfff3ffffff0000000000fffffff00000fffffffffffff00fffffc0fffff00fc0fc38f838f8000000000000ffffffffffffffffffffff00000fffffffff003f00fffffffff03f0f00700c700c7011c700c101041
  | 4, 6 => 0xfffff003ffffffffffffffff03ff0000003fffc0e6000000000000ff000003fffffff000fc00f8038f0e38e33fffffe6ffffff2fffff00fff003f003f00fc0ffc0ff03f00e00e038f838f8000e030e0c30000000000ffc00003f000000fc0fffc0fc00000000000000000000
  | 4, 7 => 0xfffffffffffffff000fc3cf8f38fffffffffffc000ffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x88fe400124a524d6dbfd7f2850055d92dabffff8f8fff6c3cfffd0f08208009e709e6410412242012a8924001b6b5b6f492496b42012444924abfffc000fff2414fffc022249257f213f22fc0ffc0ff03f11fc09038f838f8249fc3c68510fffffffe494a490924928095aed
  | 0, 1 => 0xf8924801bef5bef492496b4201211fc0fc38f838f8249fc3cf8f38fffffffedb5adb2f24f380f7affff924903fffffff492496b4201288fff00124a524dfffffff2850011fc0fc38f82090249b414f8f28202082109210922e00e300e6036666db6fe494a400924928095aed
  | 0, 2 => 0x1b6b5b6f6db6d7f6a51277000ffedb5adb20000000d7afffffe4fc3fffffff6dbfd7ffaf3a119009038f838f8000482840010aa4ad4978f8070724927d7f8f07f0e38e309e709e6e38e332e6cb655fd2febcfcb8f8b6dfc3cfdff822249256d212d22f00f380f703f
  | 0, 3 => 0xee03f03c707c707db603c3070c7006db6fc0000000b6db694bdfedffffffff6def6dddb6dbeb95aed22249257f213f22fc0ffc0ff03fee6e46c0707c7076dbb557baf2a004804838f800002492414f8f0077fdbffe494a490924928095aed666db6fffb5bf22fe4ffc0ffaff
  | 0, 4 => 0xffdb6dabffffffffff6d7ffffd244000003fffc00049200004200055d92dabcfcb8f8b6d6c3cfdfd0ff924903fffffff492496b42012bbb6db540003fff000dbeb0003f11fc0fc38f838f8249fc3cf8f388892400124a524d492496b00000f0e388009e709e6e38e33262412
  | 0, 5 => 0xff924903fffffff492496b42012a8fff211b6b5b6ffffffffee536ffffffff4dcb4d8b6dfebcbdfed22249256400240090092809502d11fc0fc30d830d8249fc3cb8f28dddb6da92ded2dd0ff0c7f08fc044249257fffc00049292804202d11d80d838f838f82496c3cf8f10
  | 0, 6 => 0x999249000001bff000496b00012ffdb6dabfffffffdb6496bd7ad2666db6fedb5ad22f24f380f7afffffe4903fffffff6dbfd7f6a512fffffffffffffffdb6dbebd7affffb2cb12db5adb2e00e300e6036444924ab6dec000fff2414bdfc0fffff903ffffffffffffff6a512
  | 0, 7 => 0x666db6fffffff22fffffd4ffffffffffffedf7adf6d34d3a2d7affffffffff6def6ddfffffffbdfed88fff0000000000924928000000006db6fc0000000b6db694bdfedccfff4ab6ded24dfffffffbdfc088fff0009210922924928042012f0e20e009e709e6618e132e2c32
  | 0, 8 => 0x55fc0fc3ffff8f86dbfc3cfaf38ffda4d83fffffff6db6d7ffaf12224924abf213f224ad495442fd20049200124a4000fff24142850099924903afa7afd492496b40010666db6fffffe400fffb694fffed22249256d212d22f40f780ff03fa8fff001b6b5b6ffffffff6a512
  | 0, 9 => 0x22249256d212d22d00d380d703f88db600124a524dfff6d7f28500fffffffffffffffdb6dbebd7affff924902494a490000000000000006db6fdb6b5b6fdb6dbebd7aff99924903f2100ddfc0242bff000226db256d632d22f3cf390f743f226db257f6b6d22ffff794ff53f
  | 0, 10 => 0x33fc9fd64902490900928095a2daab6d257f6b7f6ff92fbebf703f444924abcfc8000b6d2414fdfc0dddb6da80dec0dd03f003f00fc022249257f213f22f80fbc0f703f444924abfffc000fff2414fffc000fc00010481048249fc3c2850055fd2febffff8f8ffffc3cffff8
  | 0, 11 => 0x99fe4fc3afa7afd6dbfd7ff8f3899ffffc38f838f8b6dfebcf8f38aab6d256d632d66f10f3a2f703f55249da92949290fc0ffc028ac0889246fd24a524d492496b95aed11fc0f038f838f8249fc3ce8d30ff924902df7adf641041224201266fc003d54d954a249fc3c2f5c7
  | 0, 12 => 0x22249256d212d229009280d703fff9249036def6dd492496b0000011fc0fc23936397492914392a2a99ffffc3afa7afdffffffff8f38cc27626b826f825276fc03f80f80000000124a524d0db0c7f08500fffffffedb5adb2d24d380d7afffffffffffffe490fffb694fffed
  | 0, 13 => 0x33900903ff93ffa480496842012222492549212d22e00f380e603f444924aa4949b6f924496b95ad2f8fe4e01bef5bef6dbfd7fead3299fe4fc32da72dd6dbfd7fb8f28ffffffffcfcbcf8b6dfebcfdffd11fc0fc20902090000900090a28ccdb64abfffd24dfff6d7ffffc0
  | 0, 14 => 0xaab6d257f6b7f6ffd2ffebff03ff8fff801bef5beffffffff6a512fffff903ffffffffffffff6a5122224925644a644d91b92bf9552dffffffffcfca490b6db694fdfed99ffffc32da72ddfffffffb8f281191b93f8f838f89244aa8450d5ee03f03dc6c9c68b6d6ebc6d5d5
  | 0, 15 => 0xff924902db5adb2400410042012444924aa4948000924000095ac0ff924902494a49024924142850055fd2fea494a090924900095ae8f9924903bff7bff492496b4201210fc0e018e818e8249fc3ce8d3011fc0fc38f828f0249f434f8f38f9924903bff7bff492496b42012
  | 1, 0 => 0x55900903ffff8f8492482842010fffffffffb5bfb2fe4ffc0ffaff20249211b211b22fc0ffc0ee036206db6fc9210922f6df794fffff70000e309a509a20000000c68b6ccfff4abfffd24dffffffffffc0fffffffffffffffdb6dbebd7aff444924abdff8000f7d2414fffc0
  | 1, 1 => 0x446db6fe4948000b6db694bdfeddddb6da80d680d403c003200ec0aafff257f6b7f6ffffffffff53f0f1c71cf618f6191c71ccd19349f0a28a109e709e6e10e322e6036f9fffff3bff7bffffffffffefbe11fc0fc38f830d8249fc3cf8f282069a211b6b4922fffe714ee536
  | 1, 2 => 0xf0e79e31be71be6ff8fff2eecb600000003f210000fc02400ff000226db257f6b7f22fffffd4ff53ffafffe76de72de6f3cf3b2f7cbfee03f03c707df6fdb64beb070d70000000120852090c30c4d08100fdfbefb89ffc9ffe3fe33fe6ff6dd924da809480dd000002b00ac0
  | 1, 3 => 0xf0ebaeb89e709e6e3de336e6ff68ffff10365af65dfffffff28500f1fe0fc29f729f6410d122d2a3a20000000921092240041004201222249257f213f22d80dbc0d703ff1ff8ff39ff39fee79ff3efefbefffffffedf7adf6f3cf3b2f7efff0c30c209e709e6e386132e6c92
  | 1, 4 => 0xf0071ce610e61118600c111249f89248009e709e641041224201211fc0fc30d82090249b414b8f2811fc0fc3bfb7bff6dbfd7ffaf3af0ebaeb89e709e6f7de736ffff6ee03f000707c707db603c302002f6efbefedf7ade6f3cf3b2f7effffffffffffffffffbefbfbf7eff
  | 1, 5 => 0x33fc9fd7ff93ffafc9fffcfff3ff4ebaeba4948080924820095ae4f8f3ce31bef5befebaeb7be6cb6fffffffffffedf6ffff7b6fffff444924aadf78000f3c2010f7ec0f8fffe31bef5beffffffffeedb6060c30cf618f6001c71cc41934977000fc2db5adb20000000d2a3a
  | 1, 6 => 0x666db6fedf7ad22f3cf390f7effffdb6daa494a490924000095ac033fc0fc3ff93ffa6c9fd7cfaf3a202492549210922f40f780ff03f002402438203820240fc00f8038ffffffffffffffffbefbfbf7efff0efbefc9e709e6f7df7b6fffff66249257fffff22fd2ffc0ff03f
  | 1, 7 => 0xfbf7df749e72df6e38f3b2e6cbfddffffeb6def2ddfffffffbdfe8f0ebae31bef49e6fffe736eedb6dddb6da80dec0dd036002b00ac0a0e382109630966e38e332e64368afff04764a764dfffffff39509fff3cf32df7adf6e38e332e6cb6f8fffe309e709e6f3cf3b2e6cb6
  | 1, 8 => 0xf0e38e309a509a2e20e300e68b6f0e38e309e709e6c30c322c68b6ee03f03cf27cf27db603c3470d788fff25524a524dfffffff2852d006db6fdb6b5b6fffffffffffffffb6db57ffffffffd2ffebff03f22000003f213f22480494042012fffffffffffffffffffffffffff
  | 1, 9 => 0xf8fbee309ef49efe3fe33fe6db6f0ff8e319ef19eee79ff3eeedb6cc036028307c3074b60143020c2606186309e70922e38e310e6cb6fafffe77fef7feffffffffffdbfaafff25764a764dfffffffbd52df0c30c209e709e6c304122c68920000000120852092cb2c5d28500
  | 1, 10 => 0x404104209e70966e386132e6c92f0cb2801bef49e6fff65366a51255000da89b589b2000000042ad2a8b2c211b6b5b6fe92eb6be6036070001ce410a41000000001124977000daadb5adb20000000d7ad222249257f6b7f6ffdbffffff53f00000001b211b226c06d406a012
  | 1, 11 => 0xf145147618f6191c21cc91900911fc0fc38f838b0249fc14f8f38119009038f838f82496c3c6851088fff00124a524dfffffff2850030e08e109e109e2e08e330e6c366649b4bffffc702fff27d4fffc7ee4bf4be797c707db603c397ac799ffffc20902090924928090a28
  | 1, 12 => 0x33fc9fd7cf83cf8b49febcfdf3daafff003f6b7f6ffffffff6a5120204104760036001c01cc01900977000ffedb5adb20000000d7aff000000000001b6f000496b00012ee93f03d74fd74fdb64beb070c7f8db6c21bef5beffff6d7feed92f8fffefdbef5befffffffffffff
  | 1, 13 => 0xffffcff2df7adf6e38f332f6ebe6600003cd258d220000000470d7000000009630966618613262412fafffe77fef7feffffffffffdbfee27f27ff27ff27ff6ffc3ff0ff220090147010702d8003c007007fff7df76df7adf6f38f3b2f7cbfee27f27e707e707db693c3970ef
  | 1, 14 => 0xcc036028006c0050360003000c011fc0fc39f939fa249fc3cfaf3a0b14514520876190c31ccd08109fff3cf33fffffffebaeb7be6cb6f8fffe3008400809249280848a4004924a8000000026d241428fc0f1ff8ff29f729f6e38f332f6ebe0f18618b618f6191c70c4d19340
  | 1, 15 => 0xfffffffffffffffdb6dbebd7affee27f27c707c707db693c3070ef88fff0000420044f3cf3b220400f2e79e76de72de6f38f3b2f7cbfbb924903ffb7fff492496b4201277fdbfffffffffaffffffcfffff77d92dabffffffafff6d7cfffd2070001cf618f6190c30c4d19349
  | 2, 0 => 0xbbfe4fc3ffb7fff6dbfd7ffaf3a88fff6fd24a524dfffffffbdfed006db0000000000b6db6942850011fc0b438f838f8249fc3cf8538fee3fe3cde78de6f3ce3b2e7cf7ffffffffdffbdfef7dffbefffff000000000000000000000000000002490012001200fc0ffc028000
  | 2, 1 => 0xc30cd20852091c71ccd19349f5ffaffadf7a9f6f3cf332f7efe006db6fd2085209befbeddbdfedf0fe08019ef19ee659fd3e6a51211fc9fd78f838f8249febcf8f3d88924001b6b5b6f6db6d7f6a512f4cb2caadf789e6d344122d7ad2f1ff8ff39ff39fee79ff3efefbe
  | 2, 2 => 0x55492da8094809002d001400fc0226c96d7ff93f22fc9ffd4fff3f206186309210922e28e310e6cb6ee03f03df6fdf6ffff6fff6f5d70f1451ce410b61900018c9112490f104103618f6190820849000006600003c50585020000000070c722249257f297f2bfc3ffcdff13f
  | 2, 3 => 0x33fc0fd7df93dfa249fc3cfff3ffdfbefb89f789f6e3ce332e6ef6f5e38fb89f789f6e38e332e6ef611fc0fc28f028f0208f030f0e3830fc9e11be91beafc9fffceed368892400124a524d6db6d7f2850011d80d838f820902492414f8f00fffffffffffffffffffffffffff
  | 2, 4 => 0xf08388309e709e6c30432246096ee4bf4bffffc707fff27d7fffc744012028707c000db60000070c0fffff902df7adf6f3cf3b2624129992490004a40dd01b003f00500f0e38e31bef5befefbef7feedb6f4820802df789e6410412242012f0e3be3c9e709e6f3ce3b2e7cf7
  | 2, 5 => 0xfffbefbadf7adf6f3ce332f7ef6eefff03d74fd74ffffffff2f5c78803f0002024205db603c300000f1ff8ff20942090820920094aacf8b6da11bef5beffd2ffebee03633fc9fd6df12df2f08f3b0f7e3fee03f6fc707c707db603c397aef000000003034307492014302002
  | 2, 6 => 0xf9fffff3bff7bffffffffffefbe00000001b6b5b6f6db6d7f6a512fffffffffb5bfb2fe4ffc0ffaff31fc8fd29b129b2e00f300f6a3e88fff001b6b5b6ffffffff6a51257000dee494a490000000011ac9fffffffffb5a490fe4b680ffaedfdf3cf309ffc9ffe3ae33be6cb6
  | 2, 7 => 0xf0ef8ef09e709e6e79f736fefbe00000000000000024924142850011fc0fc20902090249b414b8f28fffffffedf7adf6f7df7b6ffffff4ebaebadf789e6f3ce332f7ef611fc0fc38f83bff249fd7ff8f3af8e3fe30be74be7fbee3f3e6cb611fc0d838f838f8249fc3cf8f10
  | 2, 8 => 0x10e00e009e309e6618e132e2c320f1c7103618f6191c71ccd08100fffffffffffedf6ffff7b6fffff33fc9fd78f83ffa249fffcf8f3f55000da80948090000000000ac0664926fffffed22fff2414fffff0e00700d608d6091c70ccd09141ffffffff69cf6999a69ac995aed
  | 2, 9 => 0xff93f93ffffffffdb64beb470d7ee024000707c707492014302002ee03f03c707c400db60280070c5aa03f03c000070792403c3050c722249257d213d22f40ff80ff03f6601b03c50585029240280070c7ee03f03c606c605db603c3050c5ffb6db57fffffffd92dbebd703f
  | 2, 10 => 0x70007fe410a410000000095aed444924abfffc307fff2557fffc2f19209029f729f641041224201288fff03d24a524dfffffff2d5c5206182109630922e38e310e64366600003c707c7074920143070c7fd9249009ffc9ff412412b42012444924abfffdb6ffff6d7ffffd2
  | 2, 11 => 0x77fdbfffcfcbcf8b6dfebcfdffd88fff001b6b5b6ffffffff6a5120000000124a524d6db6d7f28500664924abfffff22fff6d54fffd2ffffff33ffffffffffffffeedb611fc09030d830d8249fc3c2850055d92dabfffe090fff2414fffc011fc0fc38f838f8249fc3cf8f38
  | 2, 12 => 0xf9f3cf309e709ffe38e33be6cb600000000921092224924146a512f1f38f329f729f6e38e332e6cb6606186309a50922e20e300e68b6ffb6db56494a49090092809502deedb64abfffff6ffff6d7ffffd2aa02d014303470749203c302007bbffffd7cf83cf8b6dfebcfdf3d
  | 2, 13 => 0x4924a8000000002d001400fc0202082109630966e18e332e6436606db631bef5b22fffffd4eedb6ffdb6daadf7adf6f3c6132f7ed2fffffffedb5adb29249280d7afffffe4fc2df7adf6618f132f2e3aaafff257f6b7f6ffffffffff53f22249257f6b7f6ffdbffffff53f
  | 2, 14 => 0xf7e38ffedf7adf6e38e332f7effee036028707c707db60143070c2666db6fffffed22ffff794ffffffffffffe494a490924928095aed000000012085209082084900000dddb6da80948090024000000ac0ffb6db56df7adf6f10f3a2f703ff09208019ef19ee410492a42012
  | 2, 15 => 0x99b6db5400000dd00092ab0002dffb6db57ffffffff92fbebf703ff8fff8009e709e6d34d3a242012f0efbe309e709e6f7df7b6eedb6aa02d014000070700003c300007ffffffff694b6909e49ec09daedeefff6ff6def64dfffffffbdfed444924aa4948000b6d2414bdfc0
  | 3, 0 => 0x20fc8211969196ae49ff3cee536fffffffe494a490b6db694bdfed006db6fc0000000924928095aed33b49b57ff93ffafc0ffe8ff03f11fc0fc38f838f8249fc3cf8f38226db6fff213f22fedffd4fffffff924903fffffff492496b42012f1fb8fb09ff09fee39e33ee6fb6
  | 3, 1 => 0x22249257f213f22f80fbc0f703f002492540000000249b6942852d33fc9fd7df93dfaf49ffbcfff3f0f1c71cf610b6101c41cc019249222492540003f22000dbc00003ff0e79e749e709e6f78f7b2ffcbf11d809038f838f82496c3c68510f4ebaeb89ffc9e6e3fe336e6ff6
  | 3, 2 => 0x77fc0fc3ffffffa6dbfd7cfaf3a11f80f838f838f8249ec3cf8f3055fd2febfffe090fffb414fffe8ee03f03ffffc707db603c3470c7f8fffe31bef5befdb6dbebc68b6ffffffffdffbdfef7dffbefffffaa924003f6b7f6f492496b4201222249257f212d22fc0f780ff03f
  | 3, 3 => 0xfffffffffb5bfb2da4dbc0d7afff8fffe31ba51ba2fe4ffc0ee8b688fff6fd24a524dfffffffbdfed444924abfffdb6ffff6d7ffffd200000001b6b40006db24146a50011fdbfff8f838f8b6dfebcfdffda0a282109630966e10e322e6036444924abfffc922fff2414fffd2
  | 3, 4 => 0x11fdbfff8f838f8b6dfebcfdffd006c06c00000000249b414b8f28f0e38efc9e709e6e38e332f7eff070c31ce410a410145148419349f0efbefc9e709e6f3cf3b2f7effeefff03c707c707db693c3070c79992490000000dd000002b0000011fc0fc38f838f8249fc3cf8f38
  | 3, 5 => 0xfff3cf33fffffffebaeb7be6cb60f1c41c3618f6190c31c4d18308bbb6db5400036dd000dbeb0002d11fc0fff8f838f8249fc3cfdffdffffffffff7bff6ffcfff2ffeff22249257f213f22fc9ffd4ff53f0f1c71cf618f61918618c91124999fff9032da72ddfffffff28500
  | 3, 6 => 0x31c11c761836181c11ccc19309ee03f03ff27ff27db64bc3470d7ffffff32df7adf6f3cf3b2e6cb6dddb6dabffffafdfff6d7ffffd00000000004a404d01b003f00500fffffffe494a490924928095aedbbb6db540003cf8000daa80003df0820801bef49e6492412242012
  | 3, 7 => 0x11fc0fc3bfb7bff6dbfd7ffaf3a0000000186818682496c3c68510226db6fff213f22fedffd4fffff002492540000000b40b680bd02daa26d254000070700093c30002ff0e38e309e709e6e79e736eedb60a1c704760876091c71ccd191096469a6badb58922f24e300f7af6
  | 3, 8 => 0xf0e38e309ef49efe3be33fe6db6ffffff33ffffffffffffffeedb600249254000000000092800002dfce3ee389e7c9e7e3ee333e6cf6aafff256d632d66f3cf3b2f743fe02382309270926e30e302e60b6bbffffd76da76ddfffffffbdf2d0001b03c00000009240280050c5
  | 3, 9 => 0xf3ff9ff6df72df6f38f3b2f7ebfffdb6dab6def6ddfff6d7fbdfc011fc0fc38f838f8249fc3cf8f38226db6fe4002400b6db694bdfedcc03f03c006c0059360283050c533b49b57fb13fb2fc0ffc0ff03faafff256400240092492809502d000000009210922000000042012
  | 3, 10 => 0x66000003fffff22492494042012ee6ff6fc707c707fffb7d7bffef99fff903afa7afdfffffff68510fffffffffffffffffffffffffffffffffffff7bff6ffcfff2ffefff4ebaebbfffc9e6fffe736ffff6076db7fe410a410b6db694bdfeda8fff2109210922f24f380e6036
  | 3, 11 => 0xf0e79e749e709e6e38f3b2e6cbff08208009e709e6618613262412446db6fffffc000fffb694fffed004924a80000000b6d2414bdfc080e380009630966e38e33262412fff3cf32494a4908208200848a4fffffffe797e797db693c397aefee03f03c40484009240280050c5
  | 3, 12 => 0xfee3fe3cfe7cfe7fbee3f3e7cf700fc02438683868249fc3cf8538f9fffff29f729f6f3cf3b2f6ebeff924903fffffff6db6d7f6a51200000001b6b5b6f492496b42012000006fc0000000000000095aed07000102410a410000000000000000000009630966410412242012
  | 3, 13 => 0xffffffffcfcbcf8924daa8d5afd77000902db5adb2000000042012f2e79e77fe73fe6ff8fff2ffcbff1f38f339ff39fee38eb3ae6cb611fc0fc3ff938f8fc9fc3cfff38f19209039ff39fe410492a42012bb9249000003fff000496b00012ff924903fffe490492000042000
  | 3, 14 => 0xfffe4fc3cfcbcf8249fc3cf8f38dd9249000dec0dd012002b00000000c30cc0000000145148419349fffff902494a49092492800000011b40b438f838f8240fc28f8038ddffffebffffafdfffffffffff833fc9fd7fb13fb2fc0ffc0ffa3fffffcff3fffffffefbff7ffefbe
  | 3, 15 => 0x22fc9257f693f6afc9fffcff53ff0e38e31bef5befefbef7feedb6fffe4fc3fffffff492d96bd2a3a11fd2fc3afa78f8ffffc3cf8f38fcfffebbfffdbeffffffffffff6fffff903fffffffdb6dbeb42012ffffffffcb4bcb0b64fe80fdafdffdb6903ffffffffff6d7f6a512
  | 4, 0 => 0x11d80d800d800d8009003c00f0010e80e838f808e0249e434f8f30ffb6db57fb5bfb2fc0ffc0ff03fffff6febfffffffffffd7fffffafffffffffffffffffffffffffffbbb6db54000249000092800002d006c06c38f83820249fc14f8f38f5ffaffbffff9fefffff3effffe
  | 4, 1 => 0xffffffc3fffffffffffffffaf3affffffff6dee490fffb694bdfedfffffffffffe490db69280d7aedfffffffffffffffff6ffebffafffffffffffffffffffffffffffff22000256d212d220000000d703ff3ff9ff7fff3ffeff9fffefffbf446d26ebffff820ffffc14ffff8
  | 4, 2 => 0xfffbefbbffffffffffef7fffff6ff924903cfcbcf8000482840010fff7df77fffffffffafffbffcbf88db600004a404d03f003f0050011fc9fc3af83af8fc9fffcf8f38f4e38e33fffc9e6ebae332e6cb6bbffffd7ffb7fffffffffffff3fff924903fb5bfb2480494042012
  | 4, 3 => 0xf0eb8eb39ff09e6e79e736fefb611b40b4000038f8000d82800038ffdb6dabfffe490fff2414fffc0ffffffffefefefdffffffffdffd11000fc28b028b00000000d0a38ffffffffffdbffafedfffcfffffffffffff694b690fe4ffc0bdaed0b145144000361900018c900009
  | 4, 4 => 0xeefff6fffffff6fffffffffffff77000ffe494a490000000095aed11fc0fc38b038b0240fc00f8a38ffb6d903ffffffffd2ffeb6a012ffffffffffffcf8ffffebcffffdfffffdabfffffffffffffffffd288fff243a6a7a6dffffffff8538ff924903ffffffffd26d6bff012
  | 4, 5 => 0x119009020902090000000000000fffedfd7ffffffffdbfffffff3ffffff9036def6ddfffffff28500fffffffffffffb2fffffd4fffff11fc0fc38f838f8000d828d0a38ffffffffffffffffffffffffffffffffffffffffffffffffffffff0e00700c600c60118600c101041
  | 4, 6 => 0xfffffb57ffffffffffffffff53ff4820803fffc9e6492412242012ffb64b43fffffff6d2fd6bfa03af6efbefffffffe6ffffff6fffffaafff257f213f22fe4ffc0ff03f11f00f038f838f8208e838e0c30444924a80dec00003f001400fc0fffe4fc2494a490000900090a28
  | 4, 7 => 0xfffffffffffffffffffffffffffffffffffffff6ddffffffffffed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 570 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 570 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 570 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 570 then wireAt i else 0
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
  | 6 => 53
  | 7 => 605
  | 8 => 467
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff0aa90bfe9cbd7cfc5e6085f6dd35b8f3d2923deed8d220ed6113afece22efbde053a54d52c992cd031b644cf534799cc56b154c849ba10c54c52f0c4bd2586c4392063bcd1a538bbd026caba6331c4b6925769a24982c7a159d508976770809587f50e9547ed5b9049f0bb8fd3fa4688c41c4b8766bd13813f206c80605c3b711539bd6e05f46e6b1afb17685587ef6624a0d863bcad995ac8fa974cfe34a348878b324321d0af39809ed936e98d612e7e1a3b28951f9122176e54148d41060fd792e90fb169af0dec91560bfb5572097f5899
  | 7, 0 => 0x17d0b1b817115e6916c6989e165ad6cc162a77ff1615c02c160187df15e7beba153e33c314c20e4a146ac20b1467593813f1825713b0044513a9910b12f79db512dfbd1b1268610c124f981e12344f221224450012210860120d0f3e1184775f1164664f1105c6a510cb24df105fae6e101631ce0fd0eae90f9bb3750f6354fd0f3ad1d20dac57240d69f8b30d3721ed0cebf57e0ce5b7c40cbe7aec0c51f0e90c1a8ae60c18f2de0bbd3af40b9916730aec1de60a6e173a096c53c909380fd408d256430891d3ec077c0398076ca8b5074f518406ec477605f4b6be05154b0104b3b9c5048be2330469870f04597f0c04311bd202f837d301f65bcb00ddacaa
  | 7, 1 => 0x2f2ce4cc2e8bd2fe2e5e87332e51cea52e36586b2e1821642df7d7e62dc2b55f2d9f33e42d964cd22d8fa4172d5eedfb2d121e5d2cdd6e902c9af34c2c76e7bc2be875e42ba14e5f2b6264c42aafe87f2a9d14172a84f4352a7f57d22a52b62929ea602028f587ba2879f2b5282aaa3b28124cda27b71d74276fbca327658a0526bde4b626b6df3d2690bff92650a4c825dd4c8724d1ae5b249f76b3247402ee23eb44e0231151c2227764612233433e220049b520e5525020cdd0012086e9f0206c58241f3d62c71ec9a6f71df713c21d79596f1bcad3701ba3207c1b37b0251aa030a619fa848c19f6988819a3723619574436193520121931313f18c949bb
  | 7, 2 => 0x4d3e1ed84d21f0954ce3b64c4c76b6584c350c634bb054c54b49022a4af6c60349fd1e3349dd75b74982a83a494aa0a148eba98648d1af4748a074f0483e998a47a53b2446a7880d45d30e8d45c7f0564567e38b4424224d4410d9a142d14849429614b64238d4a84088dc53406ff8b64062af31405c40e33e2400eb3da1925e3d79f0be3c74cccf3c7351063c3132a73bb7bdcc3b7ba0d23acbca7e3a13611739c5acda39b5888339a231d3398eef70395d73d237ffac033798d13936e9b4de3686c1fc3610934135179ab5347febe233e5cd293347b6d53315346132041ec831e4291431ddb2e430f8a76830e2f8b83090a26530885a07300dcf042fc20649
  | 7, 3 => 0x6c73f33e6c6df3a36bc734426ba0e55a6b7f01cc6b606f4e6a42d5ae6810395f67fe43646788b519673ef015672a9d2f66afd5556613f98e65a550f965a3f96a6501cb2c64e4a61b64a7e10a640b0b2163f6989a63e0daa362fa3f2962ccf2c46212ade96143415060f4b70060c68db65fc444005ec9c80b5e5e75555d8678ed5d81b6995d2738d75ca815a85c8581a55c5f392f5bb1c78d5b5bdba75a659f5159c0a23559a76ea15991bd9f5913636a585f81d5583e83c657b36da457896fd0577cac46573d22f156b5173b56764bea564a25305627727b55fa010c54e2d8f75476faa3541c01f053f4d42853d69f4a536a91e251f84f4f4fbbe0534f3dc68f
  | 7, 4 => 0x8698f625868e90528676cf718561294c85325e868530b54b848f9194846c584a846045eb8422344c83b3d10983af9dc3837e504a8303c5de82f8317e82af60f18114bdd5800a23d07f7740317f22958b7ed72b9e7e36f1407e09bf007ddf8e827b4e07a07a5cce307a4dbe1a79fe75a079a807f879739b36796ca7a0792236a47843119678273e62780e3b1377c7038b770b5dba7646d89f763e52c0762e75cc7567283f74ae44da744b2fc673ed845973ec8ea573b93c3b7265fc2772562a0c722f1a6071e38252719afeef70ff8aad70833a4e705096566f61bd9c6e13b0096def1a866dc9ac696d9071996cf2dada6cdea6076cc2c48c6caaddd26c951aa0
  | 7, 5 => 0xa20951b7a13bc272a11191f49f55cc2d9f473ef19f3571869ee8402f9e57715f9dbfc3e49d693aad9d46d0fb9d3b690a9cf576d99c797e4c9c542b6c9b6fb6219a9a9c9d9a3e72399a3a2cdd998be164995eda8297acbdb19757991a95fbcd0f940676a0928f374991bbdcff913be5a1913362cd9126458f9117501e9114064c90c31ddf9085ce4d90660a749021a2cd9004c8ca8ff1716e8fe4f7088fb00c1f8faa386b8eec82708e8f709d8e0bc07a8da15e9c8d9f7cfb8d6b0b468d391bff8c5bedf68b313f378b00c48f8abe55c88ab5742a8a6c67b38a11c34589aeb170896c9c9e8955c375890870db88f3d1a2882df267881bae0987e64047879cb8be
  | 7, 6 => 0xbd8f8998bd5007a4bd343ab3bcb9d0f1bbd88bbfbbacd4a2bb8b5491ba4f1eabb9a197a3b9279b05b9012b50b89c9b0fb82f4b4cb7abe818b78e6097b777c4cfb745e89db6b87180b6aefbcdb69bac16b690892eb5f12616b5a4d64fb398956eb37188f5b2de4f3db2a1d77eb29efa65b14d27d4b12b8a76b0a24d24b044a1abb03607c1b032b5edaff6235bafc067caaf18598aaec2a81dae5f719fac9d4b7eac52b293ac39bebeabf99103ab658904ab4a57d0aafa63baa9c9ca00a9873909a92d13a9a7c9bb1ca7a52599a70ff54ba6b6a45ca62bfb76a5efcd55a5b7b460a5b70c88a53e5d47a4e4364da4b7ded9a47ea962a454e127a3f8e0c1a2b7fc6f
  | 7, 7 => 0xdb57c61adb126aabdaf1cd85dac79d07da7d8061da706628da208f12d9540efed9245769d83d9c09d7c9d0fdd72c570dd63069a2d621e117d58334a3d4a27a0dd46a395dd3a10dfcd39c51fed3407cefd1d9204fd1b7081dd16ba524d0ddf4f4d0aad1dccffc8818ce229952cde4a846cd955fcccd88a925ccf611f9ccf54431ccb0796dc9f7080bc952a32ec90df1b9c8677298c8024131c7846e85c639282cc62dc337c5c05a0ac506b13dc490a242c47e605ac463f80ac45af3f8c439c78cc412c2bac2938dd3c26c7280c244f79fc19d0f9bc16ce0f6c13a6001c0e62d03c07bc497c03691f8bffdfc29bfe9d392bf9f569dbf9eb5febe8be309be32d5b9
  | 7, 8 => 0xf64e6eebf5fd26dcf5237f27f50fd292f4d3bca8f4a87c20f3f424f1f3e928d1f312f003f2c921e4f20090f0f174372bf10f8f43f0f93e04f0f52b22f0efa983f0c94cbff0af8180eefdf988eee682d4ee5db8d9ee5c41c7ee587d50ee4424d3ed438186ed3c9defed10be9eeb5b6847ead474f3ea86bbdde9615dc4e89b55bce892bc86e7ce666ee668c321e5eb0704e5cf861ae4cb9d88e4c54533e4b06ecde42b15fce3d1af63e2bad37ce24d3f82e2269ec9e2134819e1ed1569e17f25fde123dac1dfdf8bdfdf7e4a35dedfcd84de83f0e0de1622acdde56c90dd777b33dd0386cadc9f5b07dc8733d7dc3ecb7bdc1e7956dbbbd8b2db8b2296db8828b0
  | 7, 9 => 0xffef333fffd52eb8ff8e117aff6babe3feff169ffefc7330feb05e48fe9edf05fe9888c1fd9c6aa0fcef2995fce00f9cfbb3eaeffb7b65c8fb762a92fb531aaefb48ea22fb1d43cffb0763e3fa98be21fa76bac0fa66c5d8fa4d8e88f9dc8960f9b23920f986b781f905cab7f8d54773f6d24ef4
  | 8, 0 => 0x22a83ace227957f71f3737ef1f233dd11e7b260f1e6c691a1dedaf2f1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d19cec221194af0fa191da051168f19c1165c071915d59321145fd9fd13d5d67113753dcd12dcf80212859ef01203cd3d1133706110fb98ac0fccaf800fc3b1df0f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0e0815b50dd52f760d82bce40ce9471e0c773f860a944c7d0a7c280e09d68ccf09cffd8208f35af207db97c807c4f17b074f5184069910f8068a02260611f02b05dedabf0542e9eb053879fc04c063540455b2390449746d03b7b65302aad2c502364b0c01dbcf08012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x426ce24241bedf3841579f7d41063c8740fbaa51404f1c0b3ff68f7c3f3c68383ef803273e95daab3dd5d1c13d79f0be3d5b38783d421e443c82caf53c5a87423c1a0eb13b7a38d33b6409d33a93fdb63a909cad3a5d6d8d39b588833958a0f338e13390378e462f375cae673674907335758c3a353ad8eb351a71ab34fa3e95343d60ba32f7a62632ebe77732c3fab1326090e2322fe9df31e4c1ee31cd2cc231caa44b315793512eaf12402e4d59812dbc729b2c1b908a2b6edaf12a92cbe42a709c1529c1469029bd37e2299e18fb298a64c9294fefd22946da2728c93b4a281f54352651bd62263c19f4254a64ef24ebbc022406283b23c8f7f123771c99
  | 8, 2 => 0x687be4eb686b79bd67fd978d67226952670c27f966a00faf6673a3f3661c891c65a9e554658d4dec657e3cb1653f837664fe0ced63e0daa36379968f632cf898615fcb71611f4c9560e28372606bdc575faa0f485f0aed525f0070025efc72495ed814615dfdfb1f5d9313835c4f4d0e5c0969285b642e405ab1743c5aa50f235a9e160e5a718fc258d9d417586cdc5d5843cc14582c6ced56f6dacc56cab36255ca6f1f549491a2547a381d53af9a6d53a138d5536d36bc52d9dbb351e8ca485169f3c25146eedb4ea4dd984d654bd94b8bd0864979bcf24881287348729a8747e83f48475dbbe8455186bb4518904744fac76444bce07c43007ac442a96605
  | 8, 3 => 0x8a80765f8a4c21108a1e349e896c9c9e87d44ae6879cb8be86ca8c4985618e7785096e75848e7339847d64f584515c6282d244e08245fc6c81a96b4a7fd0a08c7f3218677e29b6107df89e587ddf8e827cd1c3137c5cd0ed7c493b477ba151157b9511f57b71e4607b42f7367b0689127a73dcc578684b4e77cb5356775fe21d769239d87656ba3b7610422375835276757c98e97506df3b74a06e0473d84285737eae2a72973ea3722f1a60712eded37124643070c409cc6ff842d26fefbffa6fe334a96fdeeb236f7703606ecbe70b6d9071996ce1db266c7230226be59fe46bdfc9916ba28d866aa615616a49ed7c69a020e96992b6f7696c7d4d68cac957
  | 8, 4 => 0xb359fd8cb3294770b2f317fab1c03c6daf18598aaec60e88ae13f666ad5b52d7ad2b887facd12ef0ac905a35ac03c689ab8343f3ab658904aa8f5ebaaa179779a9873909a9167427a854886da8249728a7d6ccb2a7b6a8d1a787170ba6c36e48a641cd3da595d4a4a570bcdca54897d8a4df4548a4219285a3bc95ada31aba40a11191f4a0cdf1f5a02f27be9ff6a0259f665d639ed6f20d9e6b37349e2ebeaa9c0081ff9a6fb1559980045f99601a5b988a940b96d0746a95f6170295cf9faa9575775e94ba15be92e93b1e92271bc39222e770913ca0a890bdf7528f50254b8f07ff298ebfc4d98e6174548d4cfa1f8cf5db518c7642ed8c564a1f8bfe1f15
  | 8, 5 => 0xd0a04b2cd037d80ccf2bfc21ce88a557cd2c68a3ccf611f9ccaea0ebcbc2a3a1cb56f0a8cb4cccc0caff024acaea6e3dcad798a1cacc134fca247a61c9eba3e0c8d4d1d4c74fc98cc749d4ecc6961c3bc65c11b6c5d12534c439c78cc401c7bcc3fbbc62c3c94e1ec319c056c30c1d85c2f82f95c28895cfc2838668c25b793ec1c961a3c1a17268c1905420c0b1d38bc0847af0bffa6377bf932072bf5373f7bf203be4bf043721beaa9bedbe46a967be447e4cbe137c31bdadf2e6bd343ab3bca839f7bc61b383bc493651bbec2fc5bbe65413bb73ec4ebac7e909b91526ddb8d96746b883a0bab873dd03b5f3d32ab5c96880b54ee1f2b4bc9425b36f1e86
  | 8, 6 => 0xf4d53b27f4985f28f3f7ad9df3b5d1abf2d2750bf2721ab8f110d2ecf0fd7c3cf0cb414af09436ceefced22eee9ef714edd61869edc89cd9eb937f53eb6e52dfea52f08fe9c11186e9b49d18e9b0e5b2e98d012ee90c618ae6c5ad87e5b9d19ce4f1973be4c3df4fe39c45fae2b31bb3e2699555e25122e0e1daa23be1b418c1e18cd7c5e079795be052c65fe02ff8c6dff6d8e6dfdc66f4df752a01df3590d5df2178c2dec9a6b6dcdb46dbdbe4cf51db9620ccdb194a79dac79d07da3e4308d9ce1a0cd8bf007fd8a178c2d85ec19bd7202886d70629ebd6d9413cd5785759d3360f72d2ffd68cd2ef6187d2e7ae7fd292fa8ed170931fd12c9509d0a58c92
  | 8, 7 => 0xff4ee851ff42f187ff1600c5fdae81a5fbb07c3ffb7f6cb6fb443382faea3f8cfad91c3efa551912fa15893bf9305a69f83aaf27f7965a78f6ba45b7f6b1a46cf65a6128f6288c93f4ea3e47
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x40000000000000000000000000000000000000000000000000000000000080000000991508040000000000000000000000000000000000000000000000000000000000000000000000000080000001000000000000000991508040000000000000000000000000000000000000
  | 6, 1 => 0x1504040000000000000000000000000000000000000000000000000000000000000054101000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x4000000400000000000e101000084040000003000000040000000000284040000002000000000000001000000080016101000000000012101000000000000002000184040000000000000040000000000384040054101000000000000000000000040000000000000100000004000000100000001
  | 7, 1 => 0x2840400000000000000c00000030000000800000000000000000000040000000000161010000001000000010000840400000010000840400000010000000c00000010000001000000010000000000000010003840400000000000001000000000002840400000030000000c0000001000000000000003
  | 7, 2 => 0x840400000040005840400000000000000c00000020000000400000030000001000000030000000800000000000000400000010000000400000040000000c00000000000000c0054101000000080000004001504040000001000000000000000000000100000000000000100006101000000000000000
  | 7, 3 => 0x840400000010002840400000010000000c00000000000840400000010000000000161010000001000000030000000000000000015040400000000004840400000040005840400000040002840400000020000840400000010000000400000000000000c0000002000000000000003000000000000001
  | 7, 4 => 0x400000000015040400000000000000800000010000000000000010000000800000010000000c000000300000008000000300038404000000100000010000000000000004000e1010000000400000010000000800000000000000400061010000000c00000000000000c0000000000000000000000
  | 7, 5 => 0x800000030000000c00000010000000000000040000001000000000000000800000030001840400000030005840400161010015040400000039915080400000030000000000000030000000000161010000000800000040000000000000010005840400000030005840400000020000000c0012101
  | 7, 6 => 0x1000000010000001000000000000000c00000000002840400000040000000c00000030003840400000000000001000000040003840400000000000840400000020000000c00000030004840400000000000000000000020000001000000030000000400061010000000c000000000000000000e101
  | 7, 7 => 0xc000e101000000000000003000000080000000000000080000000000384040000000000184040000002000000000000002000000000000000000000080000001000000080000001000000000000004000184040000000000000040000003000000040000003
  | 7, 8 => 0x48404000000000000010000000100000008000000200058404000e101000000000000000000000100000003000000080000003000384040000003000000040000003000000000000003000000100000000000000100000000000484040000000000000040000004002144040000000000184040000000
  | 7, 9 => 0x10000a1010000000000121010003840400000000000000800000000000000400000010000001000000020000000000000000000000c00021010000000400000030001840400000030000000400000000000000000000010000000800000000000000c0000004000000100000000000000100000000
  | 7, 10 => 0x400000010000000800000030000000c000a1010000000000000000000000400000010000000800000020003840400000000000000000000020000000c00000040000000c00000000000000000000010004840400000010000000400000010000000c000e101000000040000003000184040000001
  | 7, 11 => 0xc00000000000000400541010000001000000030000000400000000000001000000010000000c000000400150404000000000058404000e1010004840400000020000000400000000000000800000010000000000000000000000400000000000000000000000000000c0000001000484040000001
  | 7, 12 => 0x184040000000000000080000000000000040002101000000100000002000484040000000000000000000001000000080000000000000080000001000000080000000000484040000000000000100000000000000100000004000584040000003000000100000003000000080000000000000000000000
  | 7, 13 => 0xc000000000000004000000000000008000000100000000000000000000000000000200000000001210100000000000000000000010000000400000010000000400000000000000000000000000e101000000100002101000000100012101000284040000004000000040000000000000000000004
  | 7, 14 => 0x20000000000000000005840400000010000000800000000000000400000040000000000000040015040400000000002840400000010000000400000030000000000000030000000000000000000000000000030000840400000010021440400000030000000400000010000000c0000002
  | 7, 15 => 0x1000000010000000000000010000001000000040005840400000000000840400000030000000400000010000000c00000010000000000121010000000c00000020000000c00000040000000c0000000000000000000000000000000000004000000000000002000000100000000000000040000000
  | 7, 16 => 0x1000000030000000c00000000000000000061010000000000000000001840400000010000001000000010000000000000000015040400000030003840400000040000000c00000000000000000000020000000c00000030002840400000020000000000000010000000400000020000000c0000000
  | 7, 17 => 0xc00000040000000000000010000000c000a1010000000c00000000000000000161010000000000000000000000c001610100000004000000100008404000a1010000000000000000000000400000000000001000000000000000400000000000001000000010000000c000e101000000000085101
  | 7, 18 => 0x4840400000030000000400000040002840400000000000000000000000000000c00000010000000000000000000000000000010000000000000010000840400000000015040400000030000000400000040000000c0000000000000100000000000000080000000
  | 8, 0 => 0x3840400000030000000000000010000000000000000005840400000030000000c000000000000004000000100000000000000100000004000e1010002840400000010000000000000040000000400000000000000c00000000000000000021010000000c0000003000000000000001000000040006101
  | 8, 1 => 0x30000000400000040000000000000010000000000000010000000000161010000000000000000000000400000030000001000000030000000800000030000000400000000000000c0000001000000040000004000000000000004000000100000000000000040000001000000040000001
  | 8, 2 => 0x1000000010000000400000000000000800000020000000c000000100000010000000400000010000000100000004000000100000010000000200048404000e101000000000000003000000040000000000000000000003000000040000003000000080012101000000040006101000000100000000
  | 8, 3 => 0xc00000030000000c000000100000000000e1010000001000000030000000400000000000000400000010000000000000040000001000000010000001000000030000000800061010000000c0000000000000040000004000000000000004000000040000001000000040000001000000040000001
  | 8, 4 => 0xc00000010000001000000010000000c000000100000000000000300000004000000400028404000000300000004000000300000010000000300000000000e101000000000000004000184040000001000000080012101000000100000000000000000000001000000000000001000000100000001
  | 8, 5 => 0x4000000000000000000000400028404000000200000004000000400000010000210100000010000000100000004000000100000004000210100000010000e101000000040000001000000000000001000484040000001000000080000004000000040000001000000000006101000000100000004
  | 8, 6 => 0x800000020000000800000010000000000000040000001000000010000000c00000000000000400000030000000c00000010004840400000020000000000000010000000c00000000000000400000040000000c0000003000000000000003000000040000001000000080000000000284040000003
  | 8, 7 => 0xc0000003000000000000001000000100000001000000040000004000000000000000000000040000001000000000000004000000100012101000584040000002000000040000001000584040000004000000100000003000000040000003000000040000001000000100000003000000040000004
  | 8, 8 => 0x400000020000001000851010000000000000000000000000000010000000000000040000000400000000000000000000010000001000000010000001000000020000000400000000000000400000020000840400000030000000000000030000000400000010000000c0000003000000040000003
  | 8, 9 => 0x10000000200000004000000100000004000000100000000000000100000004000000000000000000a1010000001000000010000000c00000030000000400000030005840400021010000000400000000000000000000000000000000000000000000c00000040000000c00000000000000c0000001
  | 8, 10 => 0x58404000e1010000000c00000030000000c0000000000000100000000000000040000000000000040006101000000000000001000000080000001000000040000002000000000000004000184040000004000000100000004000000100000001000000000000000000000080000003000000040000002
  | 8, 11 => 0x10002840400000040000000400000010000000000000010000000c00021010000000400000000000000400000010000000c00000000000000400000020000000c000000100000004000000000000004000e1010000000400000000000000400000030000000c0000000000000040000003
  | 8, 12 => 0x400000000004840400000040000000800000040000000400000020000000c00000030000000800000010000001000000020000000400061010000000400000020000000400000000000000000000010000000400000040000000400000030000000400000030000000400000030000000c0000003
  | 8, 13 => 0x400000000000000400000010000840400000010000000400000000000000c000000300000000000000200000004000000200000010000000200000004000000000000010000000300000010000000400000004000a101000584040000002000000100012101000000080000002000084040000004
  | 8, 14 => 0x30000001000000000000000800000000005840400000010000000c0000000000000100000004000000100000003001504040000004000284040000004000000040000003
  | 9, 0 => 0x1000000040000001000000040000001000000040000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1213 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1200 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1213 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 860 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 860 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 54 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 54 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366683235841756586109245373546496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99526__k11_aux

theorem PEqualNP.Outside.V_meta_99526__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235841756586109245373546496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235841756586109245373546496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99526__k11_aux.upper, PEqualNP.Outside.V_meta_99526__k11_aux.lower⟩
