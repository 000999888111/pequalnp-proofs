import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95933__k11_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1515373737377777151537373737777715153737373777771515373737377777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x1537153715371537557755775577557715371537153715375577557755775577
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xf3f3f3f0f3f3f3f0f3fffff0f3fffff0f3f3f3f0f3f3f3f0f3fffff0f3fffff
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55505ff05ff55ff055505ff05ff55ff055505ff05ff55ff055505ff05ff55ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xf3f0f3f3f3f3f3f0f3f0f3fffffffff0f3f0f3f3f3f3f3f0f3f0f3fffffffff
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x515053705375577051505370537557705150537053755770515053705375577
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x537153705371537053755770537557705371537053715370537557705375577
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1515373737373737151537373737777715153737373737371515373737377777
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xf3f0f3f0f3f3f3f0f3f0f3f0f3fffff0f3f0f3f0f3f3f3f0f3f0f3f0f3fffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x537053715371537053705375577557705370537153715370537053755775577
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x515053705371537051505370537557705150537053715370515053705375577
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (38, 6), (19, 17), (49, 17), (19, 18), (22, 18), (22, 20), (23, 21), (53, 21), (35, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (53, 37), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 38, 19, 49, 19, 22, 22, 23, 53, 35, 49, 35, 38, 38, 39, 53, 49, 51, 54, 53, 54]
def r2sG : List Nat := [1, 2, 5, 6, 6, 6, 17, 17, 18, 18, 20, 21, 21, 33, 33, 34, 34, 36, 37, 37, 48, 50, 50, 52, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x83bbb4cc
  | 5, 0 => 0xfc6186b5b36517d0a5e2e6eb236d2b7b2352f7d623419d7911927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00fa00facc00cc00cc00ccf000f000f000f033003300330033ff00ff00000000ff000000ff0000c800c800c800c8aa00aa00aa00aa
  | 0, 1 => 0x55005500550055c000c000c000c00f000f000f000f0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3256b5326a05325605326095356085327605325045
  | 6, 0, 0 => 0x325605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd9ebdff9e3c78985080fff8507e17f42cf5efebcf9cf
  | 0, 1 => 0xa1831851c38f061c38607a02f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc73e7e9860ceb1c38799e7cc5fff0007c07f000000700c78c5
  | 0, 1 => 0xf9c39d00000e0e3c7860fe03f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_79
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (3, 2), (7, 5), (13, 5), (7, 6), (70, 6), (9, 8), (11, 10), (13, 12), (15, 14), (78, 14), (67, 65), (73, 65), (67, 66), (70, 66), (70, 68), (71, 69), (77, 69), (73, 72), (75, 74), (78, 74), (77, 76), (78, 76)]
def r1sG : List Nat := [3, 9, 3, 7, 13, 7, 70, 9, 11, 13, 15, 78, 67, 73, 67, 70, 70, 71, 77, 73, 75, 78, 77, 78]
def r2sG : List Nat := [1, 1, 2, 5, 5, 6, 6, 8, 10, 12, 14, 14, 65, 65, 66, 66, 68, 69, 69, 72, 74, 74, 76, 76]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7d081b80
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0ffff0000000000000000ff00000000000000ff00cccc000000000000ccccaaaa000000000000aaaaf0f00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe78e78fff840fc2f92b3dd6d5e77bfe78840
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70e78fff000f80f8030cd6406301bc70000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(22, 6), (70, 6), (28, 12), (30, 14), (78, 14), (22, 18), (22, 20), (28, 20), (28, 24), (30, 26), (70, 66), (70, 68), (78, 74), (78, 76), (92, 76), (86, 82), (86, 84), (92, 84), (92, 88), (94, 90)]
def r1sG : List Nat := [22, 70, 28, 30, 78, 22, 22, 28, 28, 30, 70, 70, 78, 78, 92, 86, 86, 92, 92, 94]
def r2sG : List Nat := [6, 6, 12, 14, 14, 18, 20, 20, 24, 26, 66, 68, 74, 76, 76, 82, 84, 84, 88, 90]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [103759397389830]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc3ede739cfffff9be7bffc12
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0c731c368df8963bffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (3, 2), (7, 5), (13, 5), (7, 6), (22, 6), (38, 6), (9, 8), (11, 10), (13, 12), (28, 12), (44, 12), (15, 14), (30, 14), (46, 14), (19, 17), (25, 17), (49, 17), (19, 18), (22, 18), (22, 20), (28, 20), (23, 21), (29, 21), (53, 21), (25, 24), (28, 24), (27, 26), (30, 26), (35, 33), (41, 33), (49, 33), (35, 34), (38, 34), (38, 36), (44, 36), (39, 37), (45, 37), (53, 37), (41, 40), (44, 40), (43, 42), (46, 42), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52), (60, 52), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 9, 3, 7, 13, 7, 22, 38, 9, 11, 13, 28, 44, 15, 30, 46, 19, 25, 49, 19, 22, 22, 28, 23, 29, 53, 25, 28, 27, 30, 35, 41, 49, 35, 38, 38, 44, 39, 45, 53, 41, 44, 43, 46, 49, 51, 54, 53, 54, 60, 57, 60, 59, 62]
def r2sG : List Nat := [1, 1, 2, 5, 5, 6, 6, 6, 8, 10, 12, 12, 12, 14, 14, 14, 17, 17, 17, 18, 18, 20, 20, 21, 21, 21, 24, 24, 26, 26, 33, 33, 33, 34, 34, 36, 36, 37, 37, 37, 40, 40, 42, 42, 48, 50, 50, 52, 52, 52, 56, 56, 58, 58]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 9
  | 5 => 50
  | 6 => 43
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5ad9552d1fc622ecb09ae08afe663ce9fcb5d7a7a3525cc5ce68e0e3e1682f611b47b9e
  | 5, 0 => 0xf104c4edf0e9507ce5de5a57cbdd86a7cba34bf2cb09ae08c8a22155c75c5ee6c37ef961c233a979b7799edea8987bb79f7f8f219e38f4d79648467790d0010589789e6687eb304c874b975c694fdd67661a990d5fb2627c5b00c8185628010b531064324f4056334de6e1ec4c2d9f734a8f0d72450d337e436c694335681785352ecfbd33d774503202eb552c0fc33b24dd611f2393bfa61bf930d11602122815eff21f14190014102212fb0d9adc660ba115880ac18f2a0ab4c5ea0888bf5d00d5426c00d172ad
  | 6, 0 => 0xfb7f4ed8eebd49efe64eaf5dd69fd780cc3c097fc9774565c30b557bb15ac357aeb9d8ecae1f5e05acd99b96aa0e28fea8fc36118e6a8520863f18a684fccbd180ccf19d764d3db56ef5db166d686cfc6b224ff368b3c76e58d4c18b578b10374b97d5bd414062b63ead38303d7b1e3a34bd92e333ebea0f33d9cb6133641e9c32450bad31017f6d1ae554351919de0217802805118cffeb0895889d07630a1106cda7b0052efe5b00758658
  | 7, 0 => 0xd43a869fc02871debc1d1430b03b1c5f9437159c8ff96af68f8b65ae841312194e31041e3e51fe3b3d084ce726bd9f66242a74e0196926bf19570811167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa0000fafa0000fffff0f000000000ffccffccffccffccf0f00000f0f00000ffffffff00000000fac8fac8fac8fac8aaaaaaaaaaaaaaaa0000ffff0000ffff
  | 0, 1 => 0xfaeafaeafaeafaeaaa88aa88aa88aa88fafafafa000000000537053705370537ffff0000ffff00005555555555555555ffff000000000000f0f0f0f0f0f00000
  | 0, 2 => 0xffeeffeeffeeffee00000000ffffffff0033003300330033f0f3f0f3f0f3f0f3ffffffffaaaaaaaaf0f0f0f0f0f0f0f0aaaaaaaa000000005050505050505050
  | 0, 3 => 0xf0f0f0f0f0c0f0c0ff00ff00ff00ff00ccccccccccccccccffffffcc00000000fafafafafafafafaffeeffee00000000f0c0f0c0f0c0f0c0ffff0000f0f00000
  | 0, 4 => 0xf0e0f0e0f0e0f0e0ffffffffffccffccffccffcc00000000ffffaa88ffffaa88fafafafaf0f0f0f0ffffffccffff00000f0f0f0f0f0f0f0ffffff0f0fffff0f0
  | 0, 5 => 0xafafafafafafafaf0505050505050505ffffffffffff00000f0c0f0c0f0c0f0cfaf8faf8faf8faf80f3f0f3f0f3f0f3fa0a0a0a0a0a0a0a0fffcfffcfffcfffc
  | 0, 6 => 0xffffaaaaffffaaaaaaaa0000aaaa0000f0f0f0f000000000ffffffccffffffccffcc0000ffcc0000fffffffff0f0f0f0aaaaaa88aaaaaa88
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xcb3ce414d1c140cb08140cb04c40cb08a424520140c7081418510140c20404
  | 5, 0, 0 => 0xe014405432c505050cb15f0546784741570b15205432c56ca50c51d2054b68548150c5641014360548150cb5d2394b48155650cb50155432c550154cb15245432c52905
  | 5, 0, 1 => 0xcba1905432c59c152c56cd054978874150cb48a55662e548150e4152054548101650cb16305432c508150e215205432d904e50cb6c1554314184050cb14f05432c24815
  | 5, 0, 2 => 0xcb152c1432c5bc150cb64155400cb08140cb141b96d24548150cb14a85432c506c578d1dd05432c5ac150c548a01432c564a50cb141a9432c56e950cb148054315b0405
  | 5, 0, 3 => 0xcb6c205432c18555
  | 6, 0, 0 => 0xf6792775679274101660cb15204a60cb24548160cb7a374160cb15264160cb15204060de74184060cb152d0160e078474160cb79d050600b15205650cb15205560f32c548160cb1724816c432c54816
  | 6, 0, 1 => 0xcb15b48160cb79d2a162de35274160032d205550de49d28060cb15204e60cb79b76960cb78874160de6dd04060cb5c548160cb15205160032c548a50cb15206162de6cd74160032c56c150f62c54816
  | 6, 0, 2 => 0xcb79b74a60032c506150cb79d2906b432c5481618b79274160032c564150cba0548160cb79dbc160cb15206960cb79d06e6b497927416
  | 7, 0, 0 => 0x32de741858380b7927417b432de49d05c00de49d04060cb792741a5c32de48474170cb79b49d05c00032c548150cb79274145c00cb79274a60cb79274185c00cb79b74160f62de49d05c32de49d04a70cb25e49d05c32de49d0407
  | 8, 0, 0 => 0xcb7927416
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
  | 0, 0 => 0xffc204fffd2103ffafd02049080fdbdfbf7effffebc0802bf04840ffffff08124203f6f7efdfbffff52d78f5e3c9cfc00f7ec000b7bf
  | 0, 1 => 0xfffffffffffffd42562d58b273fffffff081242000908102040000ffc204fffd2102b4a1c2870d8c0ffc20408100002bcafc2bf0d8c0
  | 0, 2 => 0xfffffffffffffc000003dfb6f7f02420408100002bdafd2bf4fcf8ffffff5e3edefebcafc2bf0fcf852d78f08100002b4a1c2870d8c0
  | 0, 3 => 0xaf2bf0afc3f3e3e0f50bd42ff12c5b0b9c2e78bb7fffffc2049080fffffffffffffffffffc2049080ad29f0a7c3f3e3ff0812bf44840
  | 0, 4 => 0xaf2bf0afc3f3e3ffffffffffffffdbdfb00024203ff5e3ffff6f7fffffffafd3f3e3fffffffffd8c050d40f503c0c1fffafd3ffffcf8
  | 0, 5 => 0x52d78f5e3c9cfc0000000000000ffffffffff630142502d40b0307ffbffbffeffffd4b583d60f03070203800e0090e3feffefffbffff
  | 0, 6 => 0x3ff5e3ffff6f7f52c2045e3c0002bcafc02009080fffffffffffffff60003dfb4840ffffffafd3f3e14b5e3d78f273f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe00000f9c0003ff0f800000000f1bc18f063ff903800003e00000ffffff00000000000000000fce00003870e1c006c00fffc000ffff
  | 0, 1 => 0x3870e1ff3ec00000000000000e03e700000003fffffffff031fffc000fffc0003fff1e3c78ffe4ffc00000000000380f803e00000
  | 0, 2 => 0xf1bf9ffe7ffffc000003fffffff0e43e70f9c006c390f9c3e7fcfbffffff0e1c006c380f803e0fcf800038700000000380180060fce0
  | 0, 3 => 0xe03e00003f383c0f003c00ff00c1b018c0638b93fff06000000000e03e70f9ff3efc6fe7c00000000000000003f383ff00003e00000
  | 0, 4 => 0x3800e03f3e3ffffffc18ffe4f1bc1800000003ff0003fff00000e03e70f83f3e3fff063fff0000f1fc1ff07c0c1fff0f83ffffcf8
  | 0, 5 => 0xf1ff9ffe7c0c7fc7f063c180304fffffffffc0003c6f063c1803040e03e00f83f3e3fffffffff031f0003800e000063feffe3ff8fffc
  | 0, 6 => 0x3ff0e1ffff001b0000000e1c0000380f800000000fffc18ffffff93c60003c180000ffffff0f83f3e00000003870000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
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
  | 5 => 1
  | 6 => 11
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x84131219
  | 6, 0 => 0xec9f2da39a1c14dc8c0b847c761caa9c747725a76d5d4dc169904ec93bcc4b8e2a8a9e5e21f40ce004338c78
  | 7, 0 => 0xeab44034c0a94172b749d50a77cbd18269904ec962a89ff744efaef6448b58423ef2c9303ba453602f71dd0617a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1044003080021001c201044000000000002420104400308002100
  | 7, 0 => 0x100000000000000000000000000004000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
    [(0xaaaaaaaa00000000aaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_94

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (38, 6), (70, 6), (19, 17), (49, 17), (19, 18), (22, 18), (22, 20), (23, 21), (53, 21), (35, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (53, 37), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52), (67, 65), (67, 66), (70, 66), (70, 68), (71, 69), (83, 81), (113, 81), (83, 82), (86, 82), (86, 84), (87, 85), (117, 85), (99, 97), (113, 97), (99, 98), (102, 98), (102, 100), (103, 101), (117, 101), (113, 112), (115, 114), (118, 114), (117, 116), (118, 116)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 38, 70, 19, 49, 19, 22, 22, 23, 53, 35, 49, 35, 38, 38, 39, 53, 49, 51, 54, 53, 54, 67, 67, 70, 70, 71, 83, 113, 83, 86, 86, 87, 117, 99, 113, 99, 102, 102, 103, 117, 113, 115, 118, 117, 118]
def r2sG : List Nat := [1, 2, 5, 6, 6, 6, 6, 17, 17, 18, 18, 20, 21, 21, 33, 33, 34, 34, 36, 37, 37, 48, 50, 50, 52, 52, 65, 66, 66, 68, 69, 81, 81, 82, 82, 84, 85, 85, 97, 97, 98, 98, 100, 101, 101, 112, 114, 114, 116, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [96032633454849]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 2
  | 5 => 17
  | 6 => 80
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf1a092af1db60a8e
  | 5, 0 => 0xef3f3b0aee0105d6e0557c75d369187dcf5c9516ba30265693caa10582ed97ae66caa286563cff6e4a59b40540b1e37f2c5293102a2702d7197dbffe0bfd21f201515451
  | 6, 0 => 0xc6ff8b21c1bac198c125fb47bf8a3652bcc46fb0b73a2bf3b726badda6ccd9f39d85a954927ee5909042e3908bb956d285c3903d84eb15407f9bc9237e71ac607ceb13397bebcc2479e044d477be8cf17486e2347361db947326532f68a04e1868190a0765b4500162950ee961472c665e6532a759ad93a6567c5c8754e35e655281e73e516b562c49ff6ff249d7b28a486d9cea3c8a51813bfdc31d3bee563334455f6a324f361030390b632c7660ee299a608426c2aed02451e8d6235584151f97ee641b03a8d6189509b4178a9df5164fe45614ed581e1425552b13b4a2fb12c10ecd123ed4750c546dc10c0256310a83aab50979878a075512f8016bcec9
  | 6, 1 => 0xf6e8eb13f6603ddbf610c9ebf307b5eaf2219a66f08528e8eb787581e422cd46e0e72aede0bba9aadfbce780d20785f6d1fee87ecf5c9516cb219187ca4ef041
  | 7, 0 => 0xfee325e5f8ad5c21e37a9bc3e1bfe3c0dcd4d7f1d784c84fc18d3292b81bd132b16773e685e85c638074a8a07fb503087ec2570e79675eb66fad8d066c19aef86981f9dd6502e0db64bfc89164980b2963548af54c026c32292c55cc200bb9b714543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff000000000000f000f000f000f000f000f000f00000cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000ea00ea00ea00ea00ea00ea00ea00eacc00cc00cc00cc0088008800880088
  | 0, 1 => 0xaa008800aa008800aa008800aa0088ff00ff00ff00ff00aa00aa00aa00aaff00ff00cc00cc00ff00ff00880088f000f000f000f000f000f000f000f0fa000000fa000000fa000000fa0000ff00ff00ff00ff0000000000000000ff00ff00ff00ff00ff00ff00000000c800c800c800c800c800c800c800c8
  | 0, 2 => 0x880088008800880088008800880088ff00cc00ff00cc00ff00cc00ff00cccc00cc00cc00cc00cc000000cc0000ff000000cc000000ff000000cc000000000000ff00ff0000000000ff00ff550055005500550055005500550055ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff000000ff0000
  | 0, 3 => 0xf300f300f300f300f300f300f300f3330033003300330033003300330033ff00ff00ff00ff00cc000000cc0000fa00fa00fa00fa00fa00fa00fa00faff00ff00cc000000ff00ff00cc0000c000c000c000c000c000c000c000c0370037003700370037003700370037ff00ff00cc00cc00ff00ff00cc0000
  | 0, 4 => 0xf800f800f800f800f800f800f800f8ff00ff00aa00aa00ff00ff00aa00aaaa00aa0000000000aa00aa000000000c000c000c000c000c000c000c000c0f000f000f000f000f000f000f000ff000c000f000c000f000c000f000c0aa000000aa000000aa000000aa0000cc00cc00cc00cc00cc00cc00000000
  | 0, 5 => 0xcc000000cc000000cc000000cc0000ff00ff00ff00ff00880088008800880000ff000000ff000000ff000000ffff00ff00ff00ff00aa00aa00000000000000000000000000000000ff00fff000f000f000f000a000a000a000a0ff00ff0088008800ff00ff00880088ff00ff00ff00ff000f000f000f000f
  | 0, 6 => 0xee00ee0000000000ee00ee00000000500050005000500050005000500050ff00ff00ff00ff0033003300330033fa00fa00f000f000fa00fa00f000f0ff00ff00ff00ff00f0000000f00000fa00fa0000000000fa00fa00000000e000e000e000e000e000e000e000e0f000f000f000f000f000f000000000
  | 0, 7 => 0xaf00af00af00af00af00af00af00af050005000500050005000500050005a000a000a000a000a000a000a000a0fc00fc00fc00fc00fc00fc00fc00fcff00f000ff00f000ff00f000ff00f0f0000000f0000000f0000000f00000ff00ff00ff00ff00a000a000a000a0ff00f00000000000ff00f000000000
  | 0, 8 => 0xff00ff00cc00cc00ff00ff00cc00cc3f003f003f003f003f003f003f003fee00ee00ee00ee00ee00ee00ee00eeff00ff00ff00ff00ff00ff00aa00aa000000000000000055005500550055ff00ff00ff00ff00ff000000000000ff00ff00ff000000ff00ff00ff0000ff00cc0000000000ff00cc00000000
  | 0, 9 => 0xff00ff00f000f000ff00ff00f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe18284406080804
  | 5, 0, 0 => 0x6080851ca0c10432294c0218142283042020a5060809714a0cb0c2a1141820c14228928302845042021314a0c1082429488718142283203028f5060840e08a3410c0a11418b1010528906084045
  | 5, 0, 1 => 0x304682005
  | 6, 0, 0 => 0x1208605084d81820a1120a60640105088d8182181478a6060910508298182181420060670585082984830430292606406050885818218150046120838c0a1181823e10f0a606086053a118483047028462008605084d8d82181420a6
  | 6, 0, 1 => 0x608e0524298182181422e60608d043c29818c087968a6043028e084d818218147126060860508b18182181422b6060860508a9818238147046060808508299482181420a6060860508a181823e1420a6060938508299302181528a6
  | 6, 0, 2 => 0x431b85082981820a11b0a60608292462981821811a9e60609a050829818218cc284604c86050829810c0a4898a6060988508298190043021e60614d045a298182382020a60470284262981820a38223606086300a11819618bc20a6
  | 6, 0, 3 => 0x6086123c2981820a11423606082847c2981820a6870460608e043c2981823815e8a60609e1a08298182183821e606edd050829818218142356060860508e581823410b8a6041422326299c02181420a6065880c0a1181900414d046
  | 6, 0, 4 => 0x6082926c2981820a1230a606086452e2981820a2020a6880c10c0a118182182020a6181422d26298182087918a60608605090d818284302846060829a2429a087181420a6220c10c0a118003042020a58008605082981820afc20a6
  | 7, 0, 0 => 0xc80218142303041c6050829c182181421214e0c10c0abc20a706086050878538304322850829c182181422d14e0c10c741420a7000c1053410530006302845a29a083043028414e001821810f0a6900c10c0a10538304302844629d303043028414f1c182181420a7
  | 7, 0, 1 => 0x3041422314c0c11c181420a7060860508f45380060860524298182783028414e00182381420a6000c10c0a38230304302844a29c182181421714e0c10c0a6820a7
  | 8, 0, 0 => 0x182181420a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc2840fc284039e3c739e3c70b3d7bfb3d7bfd79f3cd79f38ffff840fff8483f0bf83f0bf90ffffffffffffecf5efc4952cf
  | 0, 1 => 0x5e7cf35e7ce3ffffffd79f3cffffffffffcfbf9e3c739e3c7cfc2fe0fc2fe43fffffc000040fffffffff8582cf5efecf5eff
  | 0, 2 => 0x1254b31254a3fffffffffffffb3d7bfb007b43f0bf83f0bf900007bf0007b7e860c32860c70fffffffffffc3fffffff0bfd0
  | 0, 3 => 0xefaf5cefaf5f130a10130a100ffffffb007b43ffffffffffffffffe0ffffec28e1c728e1c7c4c28404c28403fffffffffff0
  | 0, 4 => 0xf7dfbff7dfbfffff3cffff3af5e78405e7840041428c4142831870e31870e0f9e3c739e3c7c5c2ce05c2ce02cf5efecf4060
  | 0, 5 => 0xb007a0b007a43fffffc4952cf03d01f03d01bffffffd79e1400000000007a7f9e3c7118304cfffcf3fffcebffffffc61c3c3
  | 0, 6 => 0xfff840fff8482860c32860c70ffffff4c28503fffd73fffd7cffffffe40f143ffe103ffe120e78f1ce78f1f39e3c739e2060
  | 0, 7 => 0x5e7cf35e7ce3c000000000000460c10460c033df7effdf7effffaffcffafff3903c03903c10ffffff460c133fea103fea120
  | 0, 8 => 0xffffffffffffd71e38d71e383ffffffffffffffffffffff3ef000000a1830c3fffffff0a140ffffe0ffffec3ffe103ffe120
  | 0, 9 => 0x3fffd73fffd7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80000f8000031c38631c380030c18630c19e818f1c418f185fff000fff0003e03f83e03f80063c71063c7f4c30618000000
  | 0, 1 => 0xc60000c603fffffc18f185fff186fff00031c38631c387cc00e60c00e603fffffc000000fffffffff0000000000000078
  | 0, 2 => 0x3e33f9be33ffa30c1863001803e00603e00600000fff000ffffe70e3be70e7affffffffffe03ffffffe03f80
  | 0, 3 => 0xcf3e79cf3e7f73cf9e73cf985ffffff30018031cf9e71cf9fdfff180fff1800000000000078ffffffffffe1fffc61bffc600
  | 0, 4 => 0xc70e18c70e1f3fff1c7fff1850630000630000c30618c3060238f1e738f1e0f003803003878000c60000c600c30618c30000
  | 0, 5 => 0x3001803001803fffffc00000007f01f07f01fffffffc18c000000000000ffff1c3860183004fff000fff0003fffffce3c783
  | 0, 6 => 0x36f00036f0003040823040878ffffffcf3e6171cf8631cf87cffffffc00e0031cc0031cc000060c10060c1f31c38631c0000
  | 0, 7 => 0x3efdf73efde1ce30618e30602060c10060c013df3e7bdf3e7eff0ff8ff0fff3003803003800ffffff060c013fc0003fc0000
  | 0, 8 => 0xfff186fff19ebffffffffff8736fdf736fdffffffffffff185000000f9c39ebffffffe00000ffffe0ffffe03e30003e30000
  | 0, 9 => 0x3fff863fff87c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 73 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 73 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 73 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 73 then wireAt i else 0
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
  | 5 => 6
  | 6 => 31
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb8a57ddca3da52a0687a752550a92bc13c7799b52d004862
  | 6, 0 => 0xfddda8a0f3dbff14e5204c41d360e36fd1dacd30c466781db91d70d1b63da14aac0285d9980105f493c1cb828b6620fa86c10f387addc3cf78dee02570a2a85e6bfe2a8466c2c4d15abe33c855e37f7453e083344edae85f449fccee437697bb3e53fa0f393d861b3915c8b335287b9b208029bc0ce1612a0861fe9d
  | 7, 0 => 0xffe0a4e0da8dfe87d3ddc970b99b7f08ae8b23179c3a8c3987baa2dc66c2c4d15fbc4a4a5b2202473b40825b15eddc020e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2884090051081200a210240000000002884090051081200
  | 6, 0 => 0x21040000010800000610000014200002104000000000000061000000420000204400000508000012100000000000004840000010800000000000102200000284000000000000121000000000000210400000108000081100000000000000000000420800000e1000010220000018400000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 80 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000555500005555000055550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_110

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (3, 2), (7, 5), (13, 5), (7, 6), (22, 6), (38, 6), (70, 6), (9, 8), (11, 10), (13, 12), (28, 12), (44, 12), (15, 14), (30, 14), (46, 14), (78, 14), (19, 17), (25, 17), (49, 17), (19, 18), (22, 18), (22, 20), (28, 20), (23, 21), (29, 21), (53, 21), (25, 24), (28, 24), (27, 26), (30, 26), (35, 33), (41, 33), (49, 33), (35, 34), (38, 34), (38, 36), (44, 36), (39, 37), (45, 37), (53, 37), (41, 40), (44, 40), (43, 42), (46, 42), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52), (60, 52), (57, 56), (60, 56), (59, 58), (62, 58), (67, 65), (73, 65), (67, 66), (70, 66), (70, 68), (71, 69), (77, 69), (73, 72), (75, 74), (78, 74), (77, 76), (78, 76), (92, 76), (108, 76), (83, 81), (89, 81), (113, 81), (83, 82), (86, 82), (86, 84), (92, 84), (87, 85), (93, 85), (117, 85), (89, 88), (92, 88), (91, 90), (94, 90), (99, 97), (105, 97), (113, 97), (99, 98), (102, 98), (102, 100), (108, 100), (103, 101), (109, 101), (117, 101), (105, 104), (108, 104), (107, 106), (110, 106), (113, 112), (115, 114), (118, 114), (117, 116), (118, 116), (124, 116), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 9, 3, 7, 13, 7, 22, 38, 70, 9, 11, 13, 28, 44, 15, 30, 46, 78, 19, 25, 49, 19, 22, 22, 28, 23, 29, 53, 25, 28, 27, 30, 35, 41, 49, 35, 38, 38, 44, 39, 45, 53, 41, 44, 43, 46, 49, 51, 54, 53, 54, 60, 57, 60, 59, 62, 67, 73, 67, 70, 70, 71, 77, 73, 75, 78, 77, 78, 92, 108, 83, 89, 113, 83, 86, 86, 92, 87, 93, 117, 89, 92, 91, 94, 99, 105, 113, 99, 102, 102, 108, 103, 109, 117, 105, 108, 107, 110, 113, 115, 118, 117, 118, 124, 121, 124, 123, 126]
def r2sG : List Nat := [1, 1, 2, 5, 5, 6, 6, 6, 6, 8, 10, 12, 12, 12, 14, 14, 14, 14, 17, 17, 17, 18, 18, 20, 20, 21, 21, 21, 24, 24, 26, 26, 33, 33, 33, 34, 34, 36, 36, 37, 37, 37, 40, 40, 42, 42, 48, 50, 50, 52, 52, 52, 56, 56, 58, 58, 65, 65, 66, 66, 68, 69, 69, 72, 74, 74, 76, 76, 76, 76, 81, 81, 81, 82, 82, 84, 84, 85, 85, 85, 88, 88, 90, 90, 97, 97, 97, 98, 98, 100, 100, 101, 101, 101, 104, 104, 106, 106, 112, 114, 114, 116, 116, 116, 120, 120, 122, 122]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [135770274857217]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 47
  | 7 => 312
  | 8 => 191
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4ee661502d474c4f1e64dde7
  | 6, 0 => 0xed397d43e6dbbd67d8d9c453d7dddd2ac800288cc57ef208c5746afdc1566f51bdd49809bd2b1921b9d08a27afa7c654a5e1ca369d6faf7496158c78935ac6bc923f8e5e8b815ea77e2102b8701bb01d6a6091c86401e32f61f1b7235bc0a1605a96ada257cbde985704ab42551800134fe6e0084eb73b5a4bb33d6b4aa1080a4a219f004832a1e64586462c3ef11e1f3cd709f0394544bc2ffa5aa92c0753bf27a0ca5524e563071a1f84a119f4f5cf19d3f3f1103396f40d74ab68
  | 7, 0 => 0x243200b4242d1e8d23ffcf1d23f4142321d0a14421b0ac88203d3dec1ef5b10c1e99ebb21e8fea0f1e5716261e3926c81e0611151d9019571d2b10081c1b4f211bb2d2541b7088331aed23771aa5aeb51a48036e19d3f3f11935201218ef51af1887d7c71848b71d1735c43e166030cc164c7bca15f3cf27152fb4ee150a310714a00863144014f713fbdc6d12942db31242665c11cce6a2117aa5e91044f7810fb5417d0f74cf820dd7d5a10d6fc8200d3287870b08189a0af3449f0ada0c450a9338fe0a35e04f08ec678307e42b3507b4a9cb0676c61204e1b3c90493437b04313d370422772c0411d983037ac1ba0369f6120170ae5b016d191801210935
  | 7, 1 => 0x5180ed0e5174423a50d626204e6690584d4037b24b738f9b4a71e2144a554f4849e45bdb49617a5a4921db6a48f955de486c416945ee38c0457257e642d3ed4742ad0c0f424d1e514135385240abe5f63f9b7e3c3f3152823eed3ec03eb849473e19e1073dfdac203dc28bcb3c6007113c2f98573b52028e3a7d48a139d9bc6e386bbf5338684eb937ef0009375d3fc6371aa0ef36b224223653a20c34b6a2d434b169cd3437b00233fc8fad33cb3d6632a63d7232699c3932022fcf3083e0d4301fda2b300de1112f1f0c952ea2529b2dc3e1b02d5613732d147ac22beece0a2b56d7382a64bbd62a52c2bc287b3a1627c4031426bde4b62693d7bd254d36b0
  | 7, 2 => 0x8a765e5189da4aa7881f9cfd87a8a794875bae16865292bb83d55b4e82af60f181bd06c08109795d80b062338008703c7e2b04607dc6c8fd7a6309397a3641987a31278c7959983a793f96427907e91677bc3f9e77322ee876c9f4d1748fe6ae746508427318b3506fc67ec16e7c84e96df643806de910696dcdeca66d4453986d1ab9d26c803edc6b5d81df6a9d04e669dd655769233e1767628b266629239b6407f08863d4c3b8639367c062e7ccf75eed707c5dac5ddd5da43b845ccb34fe5c92a8e75b3a3e585b3190745a11726359ec908e59a0b77a57ffbebe56688beb5651545c562a0f6b53063c075304532252e7d78852bf51fc524136d65231bf52
  | 7, 3 => 0xaf4c1531af03fbbaae66744cae577b9aadff9006aded6b04ac4d7fd8ab82dd7eaa750ae9aa3047aeaa2d9db5a9cc4954a8e299e4a8bb7d78a829d52da745dd0ca6969977a6926183a63a46f4a5f82f42a4c6bab0a454e127a30f7804a3005f23a245842ca1770213a12ecd69a0ec6de3a0ad0c24a08de753a06a4b909f50c5769ef5815a9d8a62739d7fe0ee9cccecc29c744ad69c556fd49b641de09b07c20a9aaf8eb1993a6305992a562e98cbf54797d00e1e95b8ea39958c95da952d7dfe943ee81093c53f1392ac477a92ac29d2928f73b692165aca90188ed98f9568fc8f725fa98f645a108c755d0f8bc699bc8b22f7b48b1a20ba8af8dd748a9595e7
  | 7, 4 => 0xffcfb59fff7ee44bfe417e53fe1e2f17fc56808ff95ed688f923a70bf91c044ff687a7dbf66878b7f641e5c9f52da651f2f3079aefbe9be1ed4b5bdbeb972b9de87bdcd7e5443b97e4baa0f8e349bbb5e190c684db715c79da23aeafd987dab9d969bdaed8b2ad40d8986317d1ab605bd189a159cfc1de9bccb22fdbcc077b2bc747d50bc7476352c6c20a81c6af9efbc4524688c3e3d4c8c3df31e3c3bacf46c13998c2bfcea4f9bf245ce1bdfc065dbd816734bcfc0e63bba6b01aba125d3db9f4d328b7739ca4b70cde0bb5d444a3b3a88959b1a43039b12752d5b07fffe4
  | 8, 0 => 0x485f64c644a1f912432e9c9b42d7b8eb41af37b4416b83fa40fbaa5140fa4d0f3fe11f963fac9f453c0edef13a93fdb639993d80373450f1369ad7f0357fa9023415ef49333a7a1732f7a6263194b8c5311d5e6430f8a768302c15b82ee480802e5ad0f429cf964b2792145525405a8a24ad4d7724582c842406283b2167a4491e3e88b51dedaf2f1d9e8ed11c75e67e1b7a5e6c1b23c1681a69146e16438550158e9aab14e4c638145035bd137f559c12f6841612afea600fd78a7a0e0815b50d82bce40d3268a60bc89e8d0b2b37830a7b81a909d68ccf0985763107fa4b250653c13a060e111e057c54be04c0635402c61e3b029f3d0301bc876f00ddf2a3
  | 8, 1 => 0x9980045f98c4220c98a02c33988a940b96d8ef61943ff73d913294778fedac6c8bf9ac1f84be5e8381f3a59081e1ac76800a23d07c6652a27bf70ee077039448757c98e97433b9e773c806ee739aba4d7340ec50723112c2711983c970c409cc6ddf9bf86dc9ac696d4453986c3fb0cc6b8ac6276b8102dd6b6945db6aad1ab56a3d185d6a2af34b69be7a4869098fa367d3e13b67bbe1d96684927765dac0ce65cfa7d262d2117961c4ca096169330760de9ed75f4393855f42f66a5ec4e5225df314645c09abb45abc8ed0583b584c50b290c54f3dc68f4ea4dd984e67f5304dc826234cbc900b4c976bcf4c197ce34b31801849e3d24e4982a83a490a4135
  | 8, 2 => 0xfe214b3dfc481500fb443382fa8f48ddf96a209ff9419b13f69a8615f2d80fa1f1ba713ef0f42b2bf0c94cbff0a5c57beba09e59e9c11186e7014963e60659a2e47ff537e1daa23bdeea97d0de19c3cdddfb1bdeda3e4308d9d7a6ccd6d9413cd5ee8211d564cd27d512c8ded4171f5dd3360f72d127475fcf339d67cb9ed109cb4cccc0caea6e3dc64959c1c577fa23c4c59ecec31a71ffc231962ebf64b0b0be9151c1be33af47bdb80d55ba7e2584b988c5cfb917cd8fb7fcef00b5f3d32ab5cd03f7b45a1eb8b1ea9346afb0ccd5ae66744cac0707d9a8249728a6d4e6b7a44986029e6b37349d5ec7469d5b548d9b8539029a24df7599a889eb
  | 9, 0 => 0xf4ea3e47c56e85b2c2f82f95be137c31bd5e918cbc10e3c2b398956eac905a35a11191f49222e77085e9baae7be7163e7b9511f55c4f4d0e586cdc5d4d8b8bdc4772ad2b3dd5d1c1227957f7120d0f3e0f8bd8ba0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccffffccccffffccccffffccccffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffccccccccffffffffccccccccffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000fac8fac8fac8fac8fac8fac8fac8fac8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfafa0000fafa0000fafa0000fafa0000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff00ff00ff00ff00ff00ff00fafafafafafafafafafafafafafaaaaacccccccccccccccccccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000
  | 0, 2 => 0x5370537053705370537053705370537a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a50000000033333333000000003333333300000000000000000000ffff0000fffffafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffff0000000000000000
  | 0, 3 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffff0000ffff000000330033003300330033003300330033fafafafafafafafafafafafafafa0000ffffffffffffffffffffaaaaffffaaaaffffffccffff0000ffffffccffff0000faeafaeafaeafaeafaeafaeafaeafaeaaa88aa88aa88aa88aa88aa88aa88aa88
  | 0, 4 => 0xffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c055555555555555555555555555555555ffffffffccccccccffff0000cccc0000ffffffffffffffffffcc0000ffcc0000ffccffccffccffccffcc0000ffcc0000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0fafafafa00000000fafafafa00000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c833333333333333333333333333333333fafafafafafafafafafafafa00000000fffffffffffffffff0f00000f0f00000eeeeeeeeeeeeeeeeeeee0000eeee0000ffccffccffccffccaa88aa88aa88aa88
  | 0, 6 => 0x3333000033330000333300003333ffffeeeeffffeeeeffffeeeeffffeeee0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffff0000ffffffffffff0000ffffffffffff0000ffffccccccccccccffffccccccccccccffff0000ffff0000ffff0000f0f00000ffffccccffffccccaaaa8888aaaa8888
  | 0, 7 => 0xffffffffffffffff0f0f00000f0f0000ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0ffffffffff0f0f0f0ffff0000f0f00000ccccccccc8c8c8c8ccccccccc8c8c8c8ffffffff05050505ffffffff050505050505050505050505050505050505050500000000ffffffff00000000ffffffff
  | 0, 8 => 0xffffffffaaaaaaaaffffffffaaaaaaaafffff0f000000000fffff0f000000000ffffffffffffffffffffffffaaaaaaaa000000000000000055555555ffffffffffccffccffccffccffccffcc00000000ffffffffffccffccffffffffffccffccffccffcc00000000ffccffcc00000000ffffffff00000000ffffffff0000ffff
  | 0, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000000000005555555555555555faf8faf8faf8faf8faf8faf8faf8faf8ffff0505ffff0505ffff0505ffff0505ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000afafafafafafafafafafafafafafafaf000000000000000000000000ffffffff
  | 0, 10 => 0xfafafafafafafafafafafafaaaaaaaaaffff0000ffcc0000ffff0000ffcc0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000aaaaaaaa00000000aaaaaaaa00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f000000000f0f0f0f000000000ffffffff00000000ffffffff55555555
  | 0, 11 => 0x50505050505050505050505050505050fffff0f0fffff0f0fffff0f0ffff000000000000000000000f0f0f0fffffffff00000000000000000000555500005555fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffffffffffff1111111111111111ffffffffffffffffaaaaaaaa0000000005050f0f05050f0f05050f0f05050f0f
  | 0, 12 => 0xfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a80000fafa0000fafa0000fafa0000fafaeeeecccceeeecccceeeecccceeeeccccff05ff05ff05ff05ff05ff05ff05ff05e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffffcc0000ffffffffffcc0000ffff0000ffff0f0fffff0000ffff0f0ff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 0, 13 => 0xffffffffffffffffaa88aa88aa88aa88ffffffffffffffffffccffcc00000000fffffffff0f0f0f0fffffffff0f0f0f0ffffaa88ffffaa88ffffaa88ffffaa88aaaaaaaaaaaaaaaaaaaaffffaaaaffffcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffff0f0f0f0ffffffffa0a0a0a0
  | 0, 14 => 0xfcfcfcfcfcfcfcfcfcfc0000fcfc0000ffffffffffffffff05050505050505050000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0a0a0a0a0a0a0a0af0f00000f0f00000f0f00000f0f0000000000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffa0a0a0a0a0a0a0a0
  | 0, 15 => 0xffffffffffffffff0000000033333333fffffffff0f0f0f0aaaaaaaaa0a0a0a000000000000000000000ffffffffffff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0acfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff000000000000ffff000000000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 1, 0 => 0xffffffffffffccccffffffffffffccccf0f0f0f0f0f0f0f0a0a0a0a000000000fcfcfcfcccccccccfcfcfcfccccccccc000000000000000000000000f0f0f0f0ffffffffffffffffafafafafafafafafffffffffffffffff0033003300330033ffffffffffffffffffffffff0f0f0f0fffffffffffffffff000000000f0f0f0f
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f000000000000000000000000000005050505050505050afaf0f0fafaf0f0fafaf0f0fafaf0f0fffee0000ffee0000ffee0000ffee0000ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f332323232323232323232323232323232
  | 1, 2 => 0xffffffffffffffff03030303030303030000000000000000000000000000ffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fffffffffffffffffffffffff0f0f0f0fffffffffffffffffafafafafafafafafffcfffcfffcfffcfffcfffcfffcfffcf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 1, 3 => 0xffffffffeeeeeeeeffffffffeeeeeeeefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffffffffffffff0f0f0f00000000000000000000000005f5f5f5f5f5f5f5fececececececececececececececececffffffffffffffffffffffffffffaaaa0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c11111111111111111111111111111111
  | 1, 4 => 0xf0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffcc0000ffcc0000ffcc0000ffcc0000ffffffffffffffffaaaa0000aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f0000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0
  | 1, 5 => 0xfffffffffffffffffffff0f0fffff0f0ffff0000f0f00000ffff0000f0f00000fffffffffafafafafffffffffafafafaffffffccffffffccffffffccffffffccfffffcfcfffffcfcfffffcfcfffffcfcffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303
  | 1, 6 => 0xfffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffeeeeeeeeeeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x802010a0950807060500504030201005
  | 6, 0, 0 => 0x80206130a096020d1f0b0010608071e12001d608020d1c0b00608071b0612006041a0612001060802190b1810608020b001710608020d0b1610603020612001560807061200146040302061300608070612110060802010b00106080d0f0e0b00608020d0c0b006
  | 6, 0, 1 => 0x8020d050b236080706122a00608020612290060802240b00286040306120027604030206002660802062500106040802010010608071e06122360802010a0010608071e06240060802010b2310608022206120060807062112006080f010b001060807062012006
  | 6, 0, 2 => 0x8070d050b00608020d0b003563408070612006333206120010608010b00271060802010b0900608310d0e0b0060802240a18106080206120030608020d2f0b0060d2e0f2d00106080206050b00608020d05002c6030802010b006080d2b0f0b006
  | 7, 0, 0 => 0x8020d130a0b097080d002c2627107020d120b003e3870802060b003910708020d09002c267020d132d0038107083d020d120b00708023c0d120b00708020d133b001073a020d0b003910703020d12002c387081e0d120b0037708360206120010708020d2b120b00708071e02061200702062e120b00107
  | 7, 0, 1 => 0x80206122a0b0074508020d12002c708060b00262710708020d120b00447080213010b001073a020d130b001070802060b0900267081b020d0b00267020d12110b0038708020643120b007030206120b00387080d1209002c277420241120b001074008020d120b00708020d0b00263f708020d122a002c7
  | 7, 0, 2 => 0x8071e0d120b237080d0b4900271070802064d0b00107020d120b0014387084c0d120b00107000802010b00106084b0d0b4a2610708020d0b490900704020d120b004870447020612001070806120b0900277020d0b232638107080d0f122d0010704020d120e0b00746020d12002c1070802220d120b007
  | 7, 0, 3 => 0x802120b231d107080206120b0028708020d0e0b0026708020d250b0010704020612510010708020d0b233e2670802240b001d107460206120b0010708020d122d231070008071e06120065008020d120b00708024f120b1810745080206120b007020d120b004e387081e020d132d0070d120b232738107
  | 7, 0, 4 => 0x80d120b005527704030d120b0027704080212001d1070d12002c273810708020d0b005810708020d57120b007081e020d0b2326708020d2d0039107085606120b0010708020d0b00552670403020d0b002670802540d0b002670802120a001d10747020d12532c10708020d0b002648708020d0b5239107
  | 7, 0, 5 => 0x8020d120b005d706120b0027381070802240b0018107080206240a001070d130b00273810708071e0d130b00708020d120b005c70d132e0f0b001071b020d120b0038708020d002c3e26708020d5b002c107080206240b2310708020d120b005a708020d1200592c70308020d0b00397470206120b53107
  | 7, 0, 6 => 0x4080206122310708610d120b00107080d0f0b0026107080d130f002c107081e020d002c2670802130b001d1073408020d120b23704080206240010703080d0b00262770802060b003e2670802065b0b00107080206600b00107080206120b00597080206120a2310708020d130b5f107085e020d120b007
  | 7, 0, 7 => 0x1e020d120b233873408020d12002c7081e020d0b49007080d120b006610708020612650010708020d12290b0070806130f0b001070802640b0039107080206126300107081e02060b0026708020d005f2c10708020d13232c107020d120e0b00387620206120b0010708020d0b49003e7080206120037107
  | 7, 0, 8 => 0x80d0b00392710734080206120b00708020612690010708020d0b09003973408020d130b00708020d132b0b007080264130b00107040206411200107080206130a001070008020d050b0066808020d120b0073308070612001070802060b005f107080206130b2310708020d120b0067708070d122a0b007
  | 7, 0, 9 => 0x80206120b006f71e020d130b003870802066e120b007030802120b001d70832020612001076d08020d0e0b007080206120a18107080d0b0900262771e020d12002c387086c06120b0010708020d2a0b0026708020d120b6b0070445020d120b00704080206130010708020d126a0010703020d0b0026387
  | 7, 0, 10 => 0x8020d77120b00708020d120b0076708020d120b233e7080d120b0075107080206120b0070708020d0b002674708020d132d2310703080d130f0b0070308020d12232c7080d730b007210708020d120b00717080d130f2d0010708020d1200702c746020d0b00261071e0206120b0038708020d0b4900107
  | 7, 0, 11 => 0x337906120b0010708020d2d002610708020d120b007d70802060b007c1070d0b0026273810708020d235f2c10708020d0b497b10708020d13522c10703080206120a0070802067a002610733790d12002c10708020d12110b23703080206120b23708020d120b00307080206120b7810703080206240b007
  | 7, 0, 12 => 0x8020d130b003e708020d120b008070802120b09001d7080d0b003e2627708020d1211002c708020d120b007f70802060b235f107080d122d002710708020b00261d1070308020d13002c7080206130b5210708020d12002c3e708020d0b005926708020d120b007e708020d120b231470d120b090027387
  | 7, 0, 13 => 0x80d12232c2710708020d120b0084708020d12002c1470308020d050b00708020d1209232c708020612110b00708020d0b830026708020d13110b007080206120b0082708020d232c2610703080206130b0073408070d120b00733320d120b001078108020d0b00267080206120b003e708120b001d27107
  | 7, 0, 14 => 0x80d130b00661070802060a0026107080206120b0923708020d130b001470806240b0027107088b0d0b008a107080206890b001070802060b2326107080206240b0900703080702061200708020d12008810787080206120010708020d0b493910708020d120b0086708020d12004e2c7080206851200107
  | 7, 0, 15 => 0x80206190b0010708020d0b8d0010708020d0b003910708020d130b491070d132e0b00271070408020600261070806120a0027107088c06120b0010708020d0b4923107080206120b004e73408020d0b00267080206120a0900708020d130b004e70806120b232710708020d6a0039107080206120b00147
  | 7, 1, 0 => 0x80206130b09007080291240b0010708020d120b55237080206900b001076d020d51002c10708020d49002c10708020d128f0b007080201120b00107080d13002c2710708020d1309002c73408020d050b00708020d136a0010704080612002710708020d120b008e704080206120900708020d132d52107
  | 7, 1, 1 => 0x33790d0b002610708020d12940b007080206127a0010708020d1200552c708020d130b007670802540d12002c70802890b001d1070807061200271079308020d0e0b0076d0206510b001070802060b490010708020d0b00702670802120b00821d708020d920b0055708020d0b00763970806130b0027107
  | 7, 1, 2 => 0x9a08020d120b00708020d12050b0070802060b009910708020d0b092326708020d120b8300708020612009810708020d120b0097708020d0b2339107080d0f12002c10708020d132d0900708020d120b00967080d0f0b003910708020d120b00957080206120b0055708020d130b0055708025406120b007
  | 7, 1, 3 => 0x80264120b0010708020d120b009c7080206129b0010708020d002c3910708020d0b834900708020d13008810708020d0b004e267080206010b00107
  | 8, 0, 0 => 0x8020d120b490010808020d12650b001080008020d13002c107450308020d120b008080d13120b002710808020d12630b001080308020d9e120b00808020d13120b090080008020d129d0b007080206120b00261080004080206120010708020d130b002610808020d120b00371080408020d120b23108003408020d120b00708020d0b002326108
  | 8, 0, 1 => 0x8020d120b00707a308020d0b00261080408020d130b0010808027906120b00108084b020d12002c10808020d12690b00108a2020d120b003810808020d130a0b0010800080206130b0010708020d120b00a1108001e020d120b0038708020da0120b001083308070d120b001080802790d12002c1089f08020d120b001086d020d12510b00108
  | 8, 0, 2 => 0x80d9e120b00271084508020d120b090080008020d130b5210708020d9e120b0900808a21e020d120b0080033790d120b001070308020d120b002686d08020d120b2310808020d9e0b00261080832020d120b001083308020d120b09008084b0206120b00108000308020d120b2373308020d0b002610808020d0b00532610847081e020d120b008
  | 8, 0, 3 => 0x340308020d120b00808020d12002c27108080206a5120b001080008020d12110b0070308020d120a0b0086d08020d12002c10808020d7a0b00261080003080206120b007081e020d13120b008000308020d130b0070008020d120b003e708020d0b0052261080008020d132d00107000308020d12002c70008020d0b235f1070008020d120b00a47
  | 8, 0, 4 => 0x8020d120b00a81080008020d002c26107080d120b00262710808020d120b09002680008020d120b004e700080d120b232710708020d120b0039108080206120b00271080008020d120b001470008020d120b09237080d120b0027a710808020da6120b001086d080206120b001086d08020d130b001080008020d0b2326107040308020d120b008
  | 8, 0, 5 => 0x80d130b002710708aa1e020d120b00808020d120a0b0900800080206120b0900700081b020d120b0070008020d130b0900708020d0a0b002610808029106120b00108000802060b002610708074b0d120b0010800080d12002c27107030807020d120b0088708020d120b001080008020d1209002c708020d85120b00108a908020d120b00108
  | 8, 0, 6 => 0xa308020d120b00108084b020d0b002610808020d0b00268a10804080d120b00271080008020da00b0010708020d1273002c1080408020d120b0900800084b0d120b4a1070408020d0b0026108006d020d510b001070008020d0b4900107080d120a0b0027108000806120b002710708ac0206120b001080802790d0b002610808ab020d120b00108
  | 8, 0, 7 => 0x8020d13120b2310800080d0f120b001074b020d120b003810808020d127a0b0010808020612240b0010808024f06120b00108080d130f120b00108000308020d0b0026708070d120b002710808020d120b003e2680008020d120b00557000403020d120b007000802540d120b0076d08ae0d120b0010808020612730b00108ad08020d120b00108
  | 8, 0, 8 => 0x8020d0b49002610808020613120b001080003020d120b00387080206120b002310808020d120b00981080008020d0b003910708020d1312002c10808020d1200232c10808020d130b003910808020da6130b0010808020d120b00a71086d08020d120b0900808020d0b00262710808af1e020d120b0086d08020d0b002610808020d120b005f108
  | 8, 0, 9 => 0x3308020d12002c10808020d1200532c10808020d730b0026108080206120b001d1080046020d120b001070308020d120b0048808020d9e120b231080308020d120e0b00808020d120b09004e86d020d120b003810808020d129b0b0010800080d120b090027700080d0b00262710708070d12730b001083308020d120b231080008020d0b0900267
  | 8, 0, 10 => 0x8b1020d120b001080008020d0b003e26708020d1200522c108000d120b00273810708020d9e130b00108080206120b001810808020d0b00267b10808020d13122d0010808020d120b235f10808020d12b00b0900833080206120b00108080206120b00531083308020d130b0010808020d13120b521080308a2020d120b008ad08020d130b00108
  | 8, 0, 11 => 0x80206120a0010708020d12002c2610808020d120a0b2310800080206120b231070008020d0b005f1070008020d130b2310700080206240b00107b208020d120b0010808020d92120b0900800080d130f0b001070008020d12232c10708020d120b0900558080206120b005210808020d120b2326108000802120b001d107
  | 9, 0, 0 => 0x8020d12002c10708020d120b00261080008020d120b2310708020d120b005210808020d9e120b001083308020d120b0010808020d120b005310808020d13120b0010808020d120b002310808a2020d120b0010800081e020d120b0074708020d120b0010808020d12730b0010800080d120b00271070008020d120b090070008020d0b0026107
  | 9, 0, 1 => 0x8020d120b00271080408020d120b001080802790d120b0010808020d120a0b0010800080206120b001070008020d130b00107
  | 10, 0, 0 => 0x8020d120b00107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2bdfffdb3dfff2bdffffd5edfdbdfbf7efffffdbdfbf7efffffaf2bf0afc3e78af2bf0afc3b1c0ffffffcaf6b3dffffffcaf7e5edfffffffffffffffffff08132180ffc204fffd000ffc204fffc9040fdbdfbf7efffffdbdfbf7efffff52d78f5e3c5e752d78f5e3c4e3f
  | 0, 1 => 0xffc204fffd000ffc204fffc9040af2bf0afc3e78af2bf008032180f83d42f50bfc2f83d42f50bfe12fffffffffffffffffffffffffffc5b0b9c2e4b3dc5b0b9c2e7c5edd7f7bfdefcfffd7f7bfdeffcffffffffffffffff52d78f5e3e4f3fffffff0812000ffffff08112080
  | 0, 2 => 0x242040810000024204081000000203800e004600203800e00483800000035094c200000035081a120000000000000003dfb00016ebffffffffffffffffffffffffffffaf2bf0afc3e78af2bf0afc3f9f8af2bf0afc3e78af0200afc29140fffffffffffff00000000020100
  | 0, 3 => 0xaf2bf0582e187af2bf0582d2687fffffffffffffffc204fffe9140024204081000002420408100000fffffffffffffffffffffffb1c0fffffffffffffffd78ffffedf7fffffffffff000fffffffffdb0c0fffffffffffffffffffffffffff50958b562c5e750958b562c4e3f
  | 0, 4 => 0x3dfb0002fff003dfb00036fbf50d40f503c18750d40f503c0607af2bf0afc3a38af2bf0afc3f1e8ad29f0a7c3e78ad29f0a7c3f9f8ad2870a1c3a18ad2870a1c3b1c0ffffffcaf6b3dffc204caf68140ffffffffffffffd8000f7ee9140fdbdfbf7efffffd8000f7ee9140
  | 0, 5 => 0xaf2bf0afc3e78af2bf0afc3f9f8ffffff0812000ffffff08112080c5b0b9c2e4b3dc5b0b9c2e7c5ed3a4f463d1b4c23a4f463d183a12fffffffffffffffffff08132180fffffffffffffaf0200afc29140d7f7bfdefcfffd7c204defe8140fdbdfbf7effff50958b562e4f3f
  | 0, 6 => 0xd4200024c2000d4200002a12fff7bffffdffffff7bfffffdfff50d40f503c18750d40f503c4e3ffffffffffffffffffffffffb1c0ffffffffff000fffffffffdb0c0fff2bdcaf4b3dfff2bdcaf7c5edffc204fffd000ffc204afd09040fff2bdfffdb3d52d28d5e3e452d
  | 0, 7 => 0xfffffffffffff50c004503e0100fffffffffffff50d40f503e0707fffffffffffffffd60ffffe9747ffffffafd3e78ffc204afd29140c5b0b9c2e4b3dc5b0b9c2e7c5edffffff0812000ffffff08112080000000000000000000000000000000000f7edfff000000f7eedf7f
  | 0, 8 => 0xffffff5e3e5e7ffffff5e3d6ebfffebf40812000ffebf408112080fffffffffffffffffff5e3f6fbf0000000000000ad2870f7edfefffdbdfbf7efffffdbdfb00032180ffffffffffffffffffffffffffffdbdfb0002000fdbdfb00012080ffffff0812000ffffff08116ebf
  | 0, 9 => 0xfffffffffffffffffffffffffff0000000000000ad2870a1c1b0c0ffbffbffeffffffbffbffefffffffc204fffd000ffc204fffc9040ffd78ffffd5e7ffd78ffffcde7f52c2045e3c00052c2045e3c000052d78f5e3c5e752d78f5e3c4e3f0000000000000000000f7ecde7f
  | 0, 10 => 0xfffffffffffffffffff5e3f6fbfffc204fffd000ffc204fffc9040af2bf0afc3e780203800e024938fffffffffffffffc2040812010052d78f081000052d78f081000000203800e004600203800e004838af2bf00802000af2bf008012080ffffff0812000ffffffa9d1b0c0
  | 0, 11 => 0xad2870a1c3a18ad2870a1c3b1c0ffebf4ffffe78ffebf4ffffb1c0000000000000050d40ff7fcde7f000000000000000287000012080ffebf4ffffe78ffebf4fffff9f8fffffffffffff28084021023100fffffffffffff52d78f0812010000140b000018700140b00000607
  | 0, 12 => 0xefbbf9efe7f7d4293894e264d3d003dfb0002fff003dfb00036fbfd7f2bddefcb3dd7f2bddeffc5edf83d42f50bfc2f83d42f50bfe128723b08ec0e788723b08ec3c9f8ffffffffff000fffffffffdb0c0ffc204fffd187ffc204fffc9647af2bf0afc3e78af2bf0afc3f9f8
  | 0, 13 => 0xfffffffffffff50958b562e4f3fffffffffffffffdbdfb00032180ffffffafd3e78ffffffafd3f9f8ffd78ffffd5e7ffd78ffffcde7f52d78f5e3c5e752ffff5e3d6ebfc5b0b9c2e4b3dc5b0b9c2e7c5edaf2bf08ac2a38af2bf08ac3e1e8ffffffafd3e78ffffff0e1369b8
  | 0, 14 => 0xefbbf9efe7f7def8200efe69140fffffffffffff00000000020100003dfb0002e78003dfb000369b8fffffffffffff50d40f503e0707af0200afc1000af0200afc0904000140b000018700140b0000060750d40f503c18750d40ff7fcde7ffffffffffffff0203800e024938
  | 0, 15 => 0xfffffffffffff000000350a1b12ffffffafd3e7852d78f0e1249380000000000000003dfbf7edfeff52d60f583c18752d60f583c060750d40f503c18750d40f503c0607d5f4bfd2fcbbfd5f4bfd2ffc7efffc2040810000ffc2040810000052d78f5e3c5e752d78f5e3c4e3f
  | 1, 0 => 0xffffffffffb3dfffffffffff5edaf2bf0afc3e7802038008020100efbbf9cae6b3defbbf9cae7e5ed0000000000000000000a7c0d878fffffffffffff52d78f5e3e4f3ffffffffffffff02420408120100fffffffffffffffffff583f2787fffffffffffff000000502e0707
  | 1, 1 => 0xaf2bf0afc3e78af0200080201000000000000000ad2870a1c1b0c052d60f5e3c18752d60f5e3c0607ffc204fffd000ffc204fffc9040ffd60ffffd187ffd60ffffc964750c004503c00050c004503c0000af6bf4afd3e78af6bf4afd3f9f83a4f463d1b4c23a4f463d183a12
  | 1, 2 => 0xfffffffffffff104406101a0302000000000000000000000004e3f50d40f503c187fdfc7ff1fdb6c7af2bf0afc3e78af2bf00e0369b8fffffffffffffffffffafd3f9f8fffffffffffffffffffffffffffffbffbffeffffffbffbffefffffaf2bf0afc3e78af2bf0afc3f9f8
  | 1, 3 => 0xffffffdefefffffffffdeffefffefbbf9efe7f7defbbf9efe7fdfdfffffffffffffaf2bf0080321800000000000000fdfc7ff1fdb6c7c7b3b9cee4f7dc7b3b9cee7cdfdfffffffffffffffffffffffffff50940b502c18750940b502c0607280840210300028084021003000
  | 1, 4 => 0x29f00002e780029f0000369b8ffffffffffffffffffffffffffffd8000f7ed000fd8000f7ec9040fffffffffffff52c2045e3e0100ffffff583e187ffffff583d2687ffebf4ffffe78ffebf4fffff9f8000000502c187000000502c0607ffffffafd3e78ffffffafd3f9f8
  | 1, 5 => 0xfffffffffffffffebf4fffff9f8ffc204afd1000ffc204afd09040fffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfdfffff7dfffbfdfffffdfdffffffffffffffff2bdffffd5edffffffffff5e7fffffffffdfeff104406101808210440610180202
  | 1, 6 => 0xffffffffffe78fffffffffff9f8ffebf4afd3e78ffebf4afd3f9f8fffffffffffffd7f7bfdeffcfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff018fffc30cfff018ffffc5e4f1bc18f063f8cf1bc18f063ffe40e03e00f83c700e03e00f800000ffffffc06030cffffffc063c5e4fffffffffffffffffff00000000ffc000fffc000ffc000fffc00000000000003c000000000003f9e00003870e1c0630003870e1c001b
  | 0, 1 => 0xe00000f9c0000e00000f9c00000e03e00f83c700e03e000000000f03c00f003f80f03c00f003fe000e03e70f9fc730e03e70f9c001bc1b018c06030cc1b018c063c5e4c1b39fce7c36fc1b39fce7fc5fffffffffffffff0003870e1c001bffffff0000000ffffff00000000
  | 0, 2 => 0xfffffffffc3fffffffffffc061ff1ff98fe603ecf1ff98fe60061c0000003f9fcf30000003f9c3a1b0000000000000003fff0003ffff0e03e70f9fc730e03e70f9ff9fb0e03e00f83c700e03e00f83f9f80e03e00f83c700e00000f800000fffffffffffff00000000000000
  | 0, 3 => 0xe03e0f07c38f0e03e0f07c0607fffffffffffffffc000fffc00000e43e70f9c0730e43e70f9c001b0e03e70f9fc730e03e70f9c0000fffffffffffffffc387fffc001bfffc18fffc000fffc18fffc00000003870e1fc630003870e1ff9fb000000000000000000000000000
  | 0, 4 => 0x3fff0003fff003fff0003fffff1fc1ff07c38ff1fc1ff07c06070e03e00f800000e03e00f83c1e00000000003c000000000003f9e0fffc78f1e3f9cfffc78f1e3ffe4ffffffc06030cffc000c0600000ffffffffffffff18000f0600000f1bc18f063f8cf18000f0600000
  | 0, 5 => 0xe03e00f83c700e03e00f8000180e03e700000000e03e70000000000000000000000000000003c1e03e4fe73f9fcf33e4fe73f9c3a1b0e03e70f9fc730e03e700000000fffffffffffff0e00000f800000c1b39fce7c36fc18000ce7c0000f1bc18f063f8c00000000000000
  | 0, 6 => 0xfe70003cf3000fe700003a1bfff39ffffc36ffff39fffffc5fff1fc1ff07c38ff1fc1ff07fffffffffffffffffffffffffffc0000fffffffffc000fffffffffc0000fff018c06030cfff018c063c5e4ffc000fffc000ffc0000f800000fff018fffc30c0000000e1c0000
  | 0, 7 => 0xffffffffffffff1c000f07c0000ffffffffffffff1fc1ff07c0607ffffffffffffffffc1ffffc0607ffffff0f83c70ffc0000f800000c1b0180000000c1b0180003c1e0fffffff06038cfffffff0600604f1fc18f06038cf1fc18f0600604000000fffffff000000ffffffff
  | 0, 8 => 0xffffff0e1c063ffffff0e1c001bffc3e00000000ffc3e000000000fffffffffffffffffff0e1c001b0000000000000fffc78fffffffff1bc18f063f8cf1bc1800000000fffffff063f8cfffffff063ffe4f1bc180000000f1bc1800000000ffffff0000000ffffff0003ffff
  | 0, 9 => 0xf1bf9ffe7ffeff1bf9ffe7fffff0000000000000fffc78f1e3ffe40e03e00f83c700e03e00f83f9f8fffc18fffc38cfffc18fffc0604ffc387fffc063ffc387fffc001b0000000e1c0000000000e1c0000f1ff9ffe7c3eff1ff9ffe7c061f0000000000000000000ffffffff
  | 0, 10 => 0xe03e70f9fc730e03e70e1c001bffc000f060000ffc000f06000000e03e00f83c700003800e000018fffffffffffffffc000000000000003870000000000387000000000003800e000600003800e0000180e03e000000000e03e000000000ffffff0000000fffffff1e3ffe4
  | 0, 11 => 0xe00600183c100e00600183f9e0ffc3e0ffffc70ffc3e0fffc00000000000000000f1fc1fffffffff0000000000000003c780003ffe40e03e00f9fc700e03e00f9ff9f8fffffffffffff3e4c6031803a00fffffffffffff00038700000000f1fc1ff06038ff1fc1ff0600607
  | 0, 12 => 0xcfb3f8cfe3f7c0003800e0000180003e70003c730003e70003f9fbc1b018ce7c30cc1b018ce7fc5e4f1fc18f063f8cf1fc18f063fe040003800e000600003800e03c1f8fffffff060000fffffff0600000ffc000fffc38fffc000fffc06070e03e00003c000e03e00003f9e0
  | 0, 13 => 0xfffffffffffff00000000000000ffffffffffffff1bc1800000000ffffff0f83c70ffffff0f83f9f8ffc000fffc000ffc000fffc00000003870e1c063003fff0e1ffffff1fc18f06038cf1fc18f063c7e40e03e000000000e03e00003c1e0ffffff0f83c70ffffff0e000018
  | 0, 14 => 0xcfb3f8cfe3f7ccf8000cfe00000ffffffffffffff1fc18f0600604003fff0003c70003fff0003f9f8fffffffffffff000007001c00030e00000f800000e00000f800000003c1f000038f003c1f00000607f1fc1ff07c38ff1fc1ffffffffffffffffffffff0003800e000018
  | 0, 15 => 0xfffffffffffff0000003f9c3a1bffffff0f83c700003870e0000180000000000000003ffffffffffffffffffffc3fffffffffffc061f000007001c003000007001c0003f1fc1ff07c38ff1fc1ff07fc7e7ffc0000000000ffc00000000000000387000000000038700000000
  | 1, 0 => 0xfffffffffc30cffffffffffc5e40e03e00f83c7000038000000000cfb3f8c06030ccfb3f8c063c5e400000000000000000000f83f9f8ffffffffffffff1ff9ffe7c061ffffffffffffff0e43e70f9c001bffffffffffffffffffff07c0607fffffffffffff000000f07c0607
  | 1, 1 => 0xe03e00f83c700e00000000000000000000000000e00600183f9e0f1fc1ffe7c38ff1fc1ffe7c0607f18000fe7c000f18000fe7c0000fffc1ffffc38ffffc1ffffc0607f1c000f07c000f1c000f07c00000e43e70f9fc730e43e70f9ff9fb0e03e70f9fc730e03e70f9c381b
  | 1, 2 => 0xfffffffffffff304c07301c020300000000000000000000003fffff1fc1ff07c38ffffc7ff1ffffe70e03e00f83c700e03e00e000018fffffffffffffffffff0f83f9f8fffffffffffff0e03e70f9ff9fbffbff8ffe3ffcffbff8ffe3fffc0003800e03c600003800e03f9f8
  | 1, 3 => 0xffffffce7c36fffffffce7fc5ffcfb3f8cfe3f7ccfb3f8cfe3fdfcfffffffffffff0e03e0000000000000000000000fffc7ff1ffffe7c1b398ce6036cc1b398ce63c5fcffffffffffffffffffffffc001bf1bc18f06038cf1bc18f06006043e4c603183c903e4c6031803a00
  | 1, 4 => 0x3e00003c700003e00003f9f8cfb3ffcffff7fcfb3ffcffffdfff18000f060000f18000f0600000fffffffffffff0000000e1c0000fffffff07c38ffffffff07c0607ffc3e0ffffc70ffc3e0fffff9f8000000f07c38f000000f07c06070e03e70f83c700e03e70f83f9f8
  | 1, 5 => 0xfffffffffffffffc3e0fffff9f8ffc0000f80000ffc0000f800000ffffff0f9fc73ffffff0f9ff9fbfffc18fffff8cfffc18ffffffe4fff3f8fffff7cfff3f8fffffdfcffffffffffffffff018ffffc5e4fffffffffc063fffffffffc001b304c07301c083304c07301c0203
  | 1, 6 => 0xffffffffffc70fffffffffff9f8ffc3e00f83c70ffc3e00f83f9f8fffffffffffffc1b39fce7fc5ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 179 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 179 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 179 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 179 then wireAt i else 0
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
  | 4 => 2
  | 5 => 19
  | 6 => 141
  | 7 => 570
  | 8 => 509
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x688048b53d1c0587
  | 5, 0 => 0xc6c8c629a574b27e94f95b0d8917b968643aef6f55cd48df4d7fd8f7472d4d0738d6ac41380de2592ffc451b2ec2f8461dd75a7319e297ab189c918e16c2637b143513200a495af903b26cbd
  | 6, 0 => 0x5c9629ea5c7eae7159187ad2562a0f6b54eb8c0153abeef652e0a8ed51b075255187ef99500ec124493a7fb14909ea5c48ff5019485ad18144b966af44b6d65d42e7f3c13df9f01f3c8b29683b28a4ae3730ec5636b79da6350f6f5634df760c33ccfab13293db03320c796b2f4c7e712e11dc5c2dcc20f32d7003c92cbec0782c9206242a1f74d52910708727e8a1f326454c622562776e242d206323f3df2b22fa9e5120b596a91f05db891dbe4ea91d01c4651cd75ebc19b5c114189c918e15dcd8ab145aa27912c47a0a127d0a351196ef41110b03f90fefb9da0f1accfc0bfb2524095faea70955e4b408b5f06e06acc8d20456440604306f1f00ea2d16
  | 6, 1 => 0xd3c4c2adcb7acd78c61000efc58aa81ec36630b9c2836ce3c07bb85dbec0be3dbe974296bcc4a3fabc272f29b8dafadab1c6fafaae14b2ceadf5bb31ad506f5baa4b7b1ba9c0f997a7874fb5a7841b15a5daf356a38f584da359bcd2a21cc1b0a1d815a1a1c8fcc0a18dd639a148b7bda12f5938a023f7d09e1f4fb29a2a8cea9a1420dd99e6c05898e41f3d9833adb0975c4daf93f61b9b932900e88ee12c768e71a00c8e3afd468b3dfaac8ad91d8c8a915038893efbee872a89a8867145318630076a8513133d83307937823b44a281ea1e00812f074e80a926b5809ae4927df55b387b4a7a3e792ba6d672a207f06e5c1e86698baebc62be175c629d6155
  | 6, 2 => 0xfb9d641ff8c8dd35f7e4a1ecf50a8366f170665ff10a7692ea88f974e82a8cdbe5c9e700e2680746e0a6a322ddc98b67dba3b362
  | 7, 0 => 0x1720c0661699bfe7168978ae160015d615e81674157bea691457384813e77ce413d6764c139e1fea13525a99134569fd12da01b412d2d9e112c7ce5712373fbc120d0f3e11a2a619117a208d11662e46114ef781114e9fe2103c93001019c3b40fb609380f8bd8ba0ed30b8f0eb93ba60e470e660e150fb00cbd430d0ca42c5e0c8a27d70c51f0e90c50b1400bb847670b93d92c0b48effc0ae7b09c09a77f17098c5dfb09380fd4092cb0a5089bd3dd084d02750822b4a307f108e407ef270a07a686a9074862a906cbe99004d6aebb047df74f04709728040341580378608202da24b502a8b174025d3194023408b50220a75201fd5e7801b9117d00241436
  | 7, 1 => 0x29ac03e329636d552920c36128a985ec289db0d8286b66a5279f6743270621b626ef8f6226284f682606d52025de164a254713a624f4c5d32408f82723f5ba3523daaaca23981680231151c222ee679722b048502195525021833ea121758c33216d20eb214bf6842129bf4320c10c032022f7f51fec59ca1fe298bf1fc5d5bb1f501dd31f3e10f31eebea671ed7b4ba1ebb6f221e3fd57f1da803421d622dc91cc6865b1cb8634b1c885ade1c5fdd8f1bf5e1041bda33fb1bcbd4961b3e841b1ae0f7451a8af6b41a87a2a51a2caa781a04d41419b0e46b19a5939819a37236199a189d1974aa8019281c4b190ee44f181f445817c2f99217a70f74175e9dd2
  | 7, 2 => 0x4361a93f42d7b8eb4262d82b41f73a3841dc4ef44121384240f555e240cc05bd4062af31401e74e23f50c0933ecc1e863dab0aa53da1925e3d3a035d3c14db1f3c1464d73c0edef13bec55933bdd40a63bbe4b4b3b6ab4883ae6eb4a3ae1ea8d3a9a24a4394540953816df6337ffd1ec37dbbf0e37ada97436b9042e369ad7f0369312473648cb9a3503d8b6347febe2339ee5ab3374073f32e6bf7f32cf9917328181fc3219052f31ac4d9c319911b531339148312a713c305d900f304c1ebc2fccd13e2ee454242ed47f692e39d5ce2e36586b2e24e27c2df7d7e62dc720252d9d91822d5a85982d24b76a2d1250a42c5edd722c2d5c962b3f0dcf2a9d1417
  | 7, 3 => 0x5a0651d159ff99ab59c2f26f59826a4c58d650315839552b5795859a56d2bed85626a9f055e8acb955cf86e755c962ed5553719b54b1a44f531b31dc52c7cbb65158d782505dcea94f4815b24efcab694ed35d6a4ebea1d94e73590d4da15a284d3092cd4d21f0954d010acb4ce4c0ac4cd8853f4cc95ad54cafc42b4ca853ad4b9db92d4b302ba04b004a094acb4e804a4703a849fa1db549f3578a49b43abe49312ce24913b5a648ff501948471d1648270f3e47b9d4f747b34a91479cdda94799f20e4772ad2b4731c872471cba9c46bd154c465240e04622385e44ea8c3044e6f54444b966af448f6a41448b1557446f2023446036eb4384788b437aad9d
  | 7, 4 => 0x73a361e87340ec50722f1f9971d572e171b92bee7122f83a6ed8da046eb8f5a86e5b288d6e295eb96de7ec256d42a04f6c9a43636c49f5e96b4a48576adb2ea16a5363c46a49a07a6a1c891469bdf3a7694e861569374aad68f3786a67e71fe967daed8f677dd083677801c767764c0965610322654655766504efe464ea67f264e7d4c564a35e6b6498456f6480ba5f643dc7a963ebce2363e0daa36333ab2062c6a5e5629e205962865353626f37f661bb2db4613ae8b161218a2c60ee986160e5f572601628c45ff70b5b5faea8d75f5f88b95f2df20a5e60fb0d5e294e8c5e1180a65e0f23d95cdba0c25c334a775b6f40065a6cc2a45a50b0715a25d205
  | 7, 5 => 0x91e8810f90db2ffb90b207da8fa5c91d8f9538d68de348168d3027ac8d1432788c2d62ba8c1f03558b7971ca8acb3b1d8a31c21c89efb75b8928b08788fc8f4687ffda0c868e9052861630e4860231e385a0c616857cd912854d7a5484f69d56848f9194848ee69183d8973a83c34ba183b5fb248387904d836f16ee835861ad82759dd781f3a59080fba28a80cdb9f7806de9517fe726937eeb1ff17eea365f7ec0309b7e082d4c7d7918307d4c2e8a7d05dc227cdd56967c43f8007c0430ef7abfac7d79789812794592707910d27478ef029c784437a377a1ec97779110357707bdd976eb7841766e91d4760ff20775a260a6752523d374fa3fd473a42ebe
  | 7, 6 => 0xb0b018fbb07466e9afef0e18afe8bc0aafc58eb9afa095e0af8f6a00aea20834ae3580a7adbf0c76ace7d2ddac66b07faafa63baa97aad3aa8d108d4a87a6252a81cbdcfa796553aa7781ed1a76dcfaea71e5523a68b9523a592a6daa5151eb6a4ec992aa4d85ccca471392ca46f8489a4497af1a32ca2e7a2f5c2c6a2d4b0bba25a383aa22360a9a20951b7a18251f9a15f104fa13bc272a11191f4a0caf2dca098d416a0537a379ff75d369f15a3f79eb466349e77ac619e36c5729e0089cc9d1992669c9f29429c542b6c9a552cae99255f0198c4220c97ed2807966ea31795a18cfe9537d78c948a906193ee546a93b6f3a1934389719316f469930894da
  | 7, 7 => 0xd3db667bd3a10dfcd3999da3d2b6aafed27c52ded130158dd06dac55cf2c2d18ced45434ceb9b6ddcdd53e1bcc6abd50cb214f4fc94815a8c89102e4c7d6a76ac766024dc69ef9c6c60fcc60c577fa23c56630fac511f75ec5035164c4cb2b35c2d5e48fc2b9eebec24c9233c1609695c0db3dc4bfba1f23befd5c2bbdd40289bd5e918cbd3adb21bcf6278bbc5f084ebc10e3c2bbe8538dbb8f9513bb52cc05bb4280f2ba97fc73b9ff00ceb8c14a6eb89a4bd5b86a4586b7df36a2b7b17004b73af671b71db5a8b5e44287b587629db55bb435b495a194b45d2689b398956eb340a958b2df2d80b2da7db1b218955db1f2fb8eb1629753b0fca786b0b330e3
  | 7, 8 => 0xff39ceddfc5978d2f96a209ff957e67af7aebebbf75f624af7231d4af56323b2f182ed6cf1112eccf0f42b2bf01d3126ef4c386bed555438ed0347baecb0f16cec5b0c38eab7eaa2ea9f905bea693bf6e9b1d2dae97b99cce971455ae964d8e5e8058559e7dad2e7e7694962e668c321e6663b98e5c9e700e57c8292e554a862e4cb9d88e47ff537e42f6191e33aab69e245d607e211d4dee1518b0ee123dac1dea2a43ddcc3b97bdca3a57fdc8699b5dc465b48db6edc8cd83a2cefd75e5a1cd72631afd6a0d8ded60f97a1d5f4d95dd5e345e0d58a8fbcd57c37a9d4e74b6dd42d6ac4d3e910a0
  | 8, 0 => 0x1203cd3d12034bf411f56dd811aa665d118dea88111e3cd8100673930fc3b1df0fa7cdee0f0eb80d0e6d5e210e249e6c0dcb36fc0d22c3c10d164c570c773f860c70cee30c5d09e50bfe0a830bec28f30b2321190b0609310ab35a530a944c7d0a6e173a0a39349c0a1fa6d609ec4ea909b19a3508f35af208f1810d089092cb0833f0810819403207ed17e5072f7f9a069910f8064e1a2f0630f1ee060b2a7f05a2ea1504dcbd2404d9263804ab97a30449746d0417da7404016ee303b7b653039fa6b503954e620335e21d02b3c1190247a09802364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200be36b10028e6e60027446100094c0c
  | 8, 1 => 0x2ac303ad2a4594b82a4383fa2a134ad929c14690299e18fb28c93b4a281f543527b71d74277001772750030e2740100c26bb16d226babd8926b675c326863434256d69082538866a25050bbd24ebbc02248a766323f2acc0237eb47f2337f35b224ab559214e365b20e0c95520d8266620d3f0cc1f6c42e51f598dcd1f1de2f31eec3c9b1cf51ab41cca14431c923b1e1bfa5e071b5837d81b2838b41aea0a4d1a64ce491a53f0ab19cec22119c2c30a19adf71319056fde18d249fc17cf334217beeb92179e92531791331a168f19c1166637bb165c07191651137815ecdf7b15bea2f31526407d143b447a13d5d67113172ba712d340b4127e08431240e4c8
  | 8, 2 => 0x4d654bd94d1a47664c8095824beff0934999d4f8498e80824881287348729a8747fcc98a47aa86504747e7a84719203d4693eb18460f7327454ab35b4518904744e8ce4a431145a44273a13c4185ac304127055140c7e70740bb7374404f1c0b404bf1993ff68f7c3e70b6583dcde5873c5a87423c1a0eb13bfeaee53bbe4b4b3b7a38d33b1380523ac240543ab903833ab1dd7138e1339038b5980338475d9f3794f8c736f9afd536b8da2f368ed37d36749073353ad8eb351f28e734f24128345e83af3396ca93321af59831cd2cc22ecb0af82e8161812e4d59812dbc729b2db352fc2d7d5a112c54b4db2c10b1772b7606152b3cd3fb2aef8e702adb030f
  | 8, 3 => 0x69a020e9698745fb6905f1de687be4eb683cf02b67c3833566ef42616673a3f36633c4bb65a3f96a658d4dec6524127764fe0ced648b31c7640b0b2163e0daa3632cf8986322c2e661aab76f615fcb71611f4c9560f9e0095fe8db155fbbd8765faa0f485f78e8c65e9e16115e76f40d5e46c38d5d9313835d72f30a5cd9d4965c99a7b05b642e405b104e755ab1743c5a3189ca59c2f26f58afec95586cdc5d5843cc1457071c3856cab362560e573b55eec6f455ca6f1f55c29590552e332854faa4b654b7c9be53e0855e53a138d55309255d53064a7252f4ce405288adbf51e8ca4850a5f51e50a438ce4fd860234f23b3f54efcab694eee4c044e37e7e9
  | 8, 4 => 0x869920c383eba4b28379858d82c2d503826e746481825f1680f8674380bf2f298059a2527f4c37c27f2e50fd7ed6088b7e66cd0b7e439ce07e29734e7df89e587dbe67387d7af2fe7d23de617c5139427b82b3777b71e4607b6994847b34b1e67b0410d47aa961167a72d5957a4a86af79bacece78b37b627885f9ca78684b4e77a3a0f8776da1b87761408c76f5200b7610422375ae762f757993917506df3b74b9889f748f851c7487d28873f5bfea7294d768716e180b7124643070a561d76ffad12e6fe334a96f47afdd6f35f92e6efb5b9c6ecbe70b6ea32dac6e059c406db13d6a6cf2f4b66c2af9786bdfc9916ba546ec6ba28d866a5537a66a2305c3
  | 8, 5 => 0xaec60e88adb40031ad2b887fac905a35ac408e09ac03c689aba72f48aaaa1b96aa8f5ebaaa5b6ceaa9dcb0daa9167427a850758ba7d6ccb2a787170ba75b7a56a6c36e48a6132c8fa5b90342a4219285a32ca2e7a0953c5ea02f27be9efa078e9eb37de09ea809f79e7d514a9e3f7c469e2240289b58f4209b1796dd9a6fb15599714ea499563c29989e38da97508b10971b78fa96ebd01496215a7395beaa3695a5e402958eb8279572276395152c9b941f9bb893cd976f92e93b1e92271bc390bdf7528d7d2b808cf9d90f8cf5db518ca08ee28c6d69d98bd5dd3d8b46ae3389faad6a88dea56e8877f910873abcfc872a4b4686df1b5f86ca8c4986ac8cc8
  | 8, 6 => 0xd63dc9fbd5a17579d5971706d4cda1f0d4950c5cd449693cd3c51b14d303e22ad2ef6187d2949537cf7e006acf539ec1cf2bfc21cf1ff9efce24560ecd75390ecd087d4bcc72b8d1c93813c2c894752ec78e6c5ac749d4ecc6fbf02ac5abd254c4fea445c4c8dfafc4c3a943c401c7bcc3c94e1ec3106de0c2d61e80c28895cfc1c961a3c1c2c016c1a17268c1809138c1162fb5c0b1d38bc01f313fbe91d0bebe46a967be3fcc75bd9dfabbbceb6dddbc493651bc272f29bbe65413bb73ec4eba6412eaba5dd02cb94a71c2b94a176eb8c5c946b7304f88b6ad522db5416367b36f1e86b3294770b2840b19b1c03c6db0ede802b09ce57cafe6373aaf547629
  | 8, 7 => 0xff1600c5febb9e42fdcbb131fb7f6cb6fad91c3ef85f30ddf6434feef50052a3f4ea3e47f4d53b27f4a87c20f3b5d1abf3710a6af3481209f2721ab8f11ca230f08bbb4af023cf4bef56e089ef463ff4ef3b14b5eed3e918edf62259eb9a0147ea5724e2ea52f08fe9c238a6e98519f3e955a311e8ed1c5be8748adce7919837e6c9add1e5b9d19ce5b3348ae5439b84e5039f0ae4ee52bee48b24f7e3bc4c74e39c45fae1b418c1e1693461e145aa89dffc3c88dff6d8e6dfe85ed1df995cf2df677197df2178c2dda70b2cdd2676c2dcdb46dbdcae7700db30b50fda5a1057da3bba91d980a4dad76b586dd7202886d64c01ab
  | 9, 0 => 0xfbb07c3fd54d50f2d292fa8ecd3d5fe9cd087d4bb777c4cfb2f317faaa179779a68b9523904481bd7c19601d6aa615616992b6f763e0daa34328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf12402a92cbe419d9378515d5932113753dcd11f2fca40ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x105d831481400860c541481400
  | 5, 0 => 0x49d8314814000000025041201000c551412300001053140a3000004131481300860c5008814007611831481400105d831481400000c54148130080588600c54000000000000001089d83148140000105008c530000105620c530087588600c54000000025041201860c54148140000105068c53000000000000001
  | 6, 0 => 0xd8610813020011c564c530000000000000010004131402300000c5621053000000000000001000002044120000041620c53000001e3140230000000000000010001a620c5300001d4424c530000181600c5300000000000e1010009d600c5300001d831481300000000001210100041068c5300000123140a30000000000411010000000012101001d831481300000c541481300000c55141230000158564c5300001453140a300000593140a300001d831481300000c506881300000000010810300000001081030000000000001
  | 6, 1 => 0x5931540300001d831481300000000010810300000001081030000051412200000000000000100000000000010009831402300000c500881300000000004110100118314813000000002905200000000000000100000514c520000000000000010015d460c5300000c52044130000081068c53000009931500300001c8564c5300000c50581230000188600c530000000000021010018400881302000000000e101001c831402300001d83148130000141315403000000000006101001453141630000000514c52000018531551300
  | 6, 2 => 0x10000000000001000c504841300000002504120100000160812020001e31412300000413140a3000009831402300001d8314813000001e3140a3000008031481300000000000610100145068c5300001503155130000000000121010001e620c53000000000002101001d831481300001d8314813000000000084101000000000210100000000000010000000108103000000010810300000000841010011561081302001c0564c5300000000000a101000000000a101000002504120100000000061010011d600c5300
  | 6, 3 => 0xc5164803000009d068c530000148524c5300000193140a3000000031441200000c5204123000000000000001000000000000100188624c5300001c8604c530000000068c5200001d831481300000593140a300001c1620c530000000514c520000000000000010011c604c5300001c8464d530200158460813000001231402300001c42040e302001c831412300000156108130200000000000010009d068c5300000023140a3000000010448202000c56150830000000000411010018531541300001453140230000145620c5300
  | 6, 4 => 0xc5615503000000020505200001d831481300001d83140a300000000000610100118314813000000000041101000c52604130000000068c5200000000000000100000414c52000000000905200001d831481300
  | 7, 0 => 0x70000002802202000000088120000000620c5200000000540a20200000000000010000000000003000000000000000000000000000000000012101000004608120000000000121010000000145100000005610920000000049152020000000812200000000000000000000000000040000046149200000003140a200000000000000000000314812000000046081200000000000000700000204412000000000000007000000000000700000028022000000046081200000000688120200000000000070000000002100
  | 7, 1 => 0x600000008122000000000000005000000000000500000000000050000000012101000003148120000000000000010000000000005000000000000100000000000050000000000001000000000000100000000000010000031402200000000000e101000000480e202000002600220000000008812000000000000003000000540e2020000000000001000000000000600000525482000000000000001000000000000000000620c520000000654c82020000000000006000000280e20200000315052000000000000003
  | 7, 2 => 0x1000000000000200000000000040000001881200000000000000800000054812020000000000007000000180e202000000000000800000000000070000000000000000000000000300000000000030000002816200000000001210100000315502000000005406202000000000000000000000000070000000000005000000000000600000501412000000006881200000000000610100000000000070000000000007000000000000800000460c920200000605152020000006881200000000180a2020000000000005
  | 7, 3 => 0x68c520000000000411010000001812200000000000e1010000031481200000000000e101000003140a20000000564c5200000002650020000000000000010000001816200000004141220000000000000050000000000003000003150120000000315452000000002812200000000000000400000000000080000000006101000000000610100000058122000000000000008000000000000400000000000050000000000005000004310d202000002040e2020000002905200000000000000100000000000040000000000001
  | 7, 4 => 0x30000065500202000004648120000000000000050000046081200000000180220000000314122000000000000005000000480e20200000314d5202000003150520000000204122000000000000000000000000000100000000000000000000000006000003141620000000624c520000000561092000000000000001000000000000800000000000050000000002101000003148120000000000000070000031412200000000000000500000000000010000000000002000000000000300000000000060000040101202
  | 7, 5 => 0x524022000000000108100000000000000400000460c52000000000002101000000000000100000000000000000031441200000005014120000000000000060000000000002000004648120200000000000060000000000007000003140220000000260022000000000006101000006540a202000000088120000000000000020000000048102000000008110000000000000010000000000004000000004110100000620c5200000006540a202000000000000100000264c0202000000000000700000000061020000000000004
  | 7, 6 => 0x2816200000002008120000000000161000000000006101000000000210100000524c5200000000000000800000000000010000054151200000000000000600000000000010000005812200000003154520000000415152020000000000005000000000000100000000000020000000000000000000000000000000000121010000026002200000000008410100000000021010000031441200000000000000100000000000010000041416200000003608120200000000000050000001802202000000000000700000028d5202
  | 7, 7 => 0x1000000000000400000000021000000026500200000000484120000000314812000000000881202000000000000500000204d520200000019492000000000000003000000000000000000464d5202000003140a200000000284120000000018d5202000000581220000000068c52000000036081202000000000a1000000026002200000002140220000000018812000000026500200000003141220000000000000080000026002202000000000000100000008812020000000000001000000000e1010000061081200
  | 7, 8 => 0x210100000624c5200000003140a20000000008812000000000000001000003140220000000000000020000000000001000002600220000000008812000000000000003000000000000100000028022000000000000000000000004110100000315452000000000000001000000000000000000620c520000000524c5200000000188120200000000000000000052481200000000000000100000514022000000000000001000000004110100000460812000000000000004000003141220000000460812000000001802200
  | 7, 9 => 0x54151200000000000000400000000000030000065480202000001640a20000000000000070000031545200000002601620000000000021010000000000005000000000000000000000000010000000000008000000180220000000000000070000000000000000003141220000000464c52000000001881202000002148120000000000000080000000000000000000000610200000048d52020000000000005000003144120000000000000010000000812200000000000a101000000004110100000000000010000006881202
  | 7, 10 => 0x2041220000000000801000000000016100000003148120000000000000010000000041101000003148120000000000000000000002816200000003140a2000000061081202000002041220000000000000070000000000007000006108120000000000000040000031508200000000000000200000260022000000051481200000000000210100000009152020000000000007000000288120000000018812000000000000005000000000000400000314022000000020081200000000188120000000000481020000000000003
  | 7, 11 => 0x81220000000264152020000000000001000006540a20200000000000060000000002100000006108120200000000000010000002802200000000000210100000265402000000001915202000002600220200000610812000000000000005000004010120000000000000030000020081202000000010810300000525482000000000000001000000640a20000000000000030000031545200000004310d2020000061481202000005610920000000314122000000000000001000000000000100000000000070000000000000
  | 7, 12 => 0x100000000000050000000000008000000000a10000000068d52020000000002101000000280220200000000000070000000000000000000540220200000260022000000026002200000000180a200000000000000100000200812000000020515202000000280220200000000000050000020081200000005415120000000614812000000000000008000006108120200000620d520200000620c520000000000000060000000000004000000004110100000000000000000020515202000000004110100000604c5200
  | 7, 13 => 0x70000052548200000000640a20000000000000030000000881202000000180a2020000000000006000005240a20000000314122000000031441200000002041220000000018022020000000000007000000180220000000068c5200000003140a200000000000000000000000000050000036081202000000000000500000000411010000000000000000000000000100000000000040000000000004000006108120000000000000080000001812200000000681520200000000161000000061081200000000080e202
  | 7, 14 => 0x2000000000000500000000000010000031402200000002040e202000000000000600000000000000000005481202000000000e101000000000000500000028852000000000000001000000081220000000620c5200000000000000400000000000010000000000004000000000e10100000000000010000000006101000000180e202000003148120000000524122000000001802202000003140220000000028022000000005406202000000000a1000000000881200000000000610100000460812000000031402200
  | 7, 15 => 0x31540200000006550c2020000020412200000000281220000000620c520000000000000000000042412200000003140a200000000000000300000000000040000000000002000000000000500000018122000000000000000000002040e20200000000000080000001881202000000688120000000054812020000000000006000000180a20000000068c5200000000280220000000000000080000002881202000000000000000000018812020000042508202000000640a20200000214122000000000000000000002040e202
  | 7, 16 => 0x10000000000008000000000000400000068c520000000620c520000000000000010000000006101000006540a202000000000610100000000000000000000000004000000004110100000000000050000000000005000000000000400000600c52000000000000005000000000000300000260022000000046081200000000000000500000314812000000052548200000000640a2000000000000004000000000000500000068c520000000260152020000020412200000003141220000000315512000000000000000
  | 7, 17 => 0x68c520000000000000030000000000004000003140220000000610812020000000006101000000581220000000620c520000000604c520000000068812000000036081202000006108120200000260022000000000000004000003144120000000000000000000036081202000003144120000000000000030000031480200000000000000100000200812020000031402200000000000000500000000000040000000841200
  | 8, 0 => 0x6102000000014510000000000000070000000006102000000000000500000000c81020000000000000000000000000800000001501000000000041100000000000000100000000000010000000000001000000000000400000000c5100000000000000700000000121020000000000001000000000000000000000811000000000041101000000000000100000000000060000000000008000000000000700000000161000000000012102000000000000200000000411000000000000005000000000a10200000000c5100
  | 8, 1 => 0xa10000000000c510200000000061000000000041102000000000000000000000021000000000012102000000000210000000000811020000000000005000000010110000000000d510200000000000010000000012100000000000000100000001001000000000000001000000008510200000000161000000000109100000000000000400000000000030000000000007000000000000100000000021000000000002101000000001210200000001491000000000000006000000000000500000000000010000000000001
  | 8, 2 => 0x10000000006100000000000210000000000000000000000002100000000000a10200000000000050000000000002000000000000200000000d51020000000000008000000000000300000000000070000000105102000000000e10200000000d5102000000001210000000000000000000000000001000000010c102000000000000400000000000080000000015102000000000a1000000000000007000000000000100000000000060000000000008000000000a1020000000081102000000000210200000000d5102
  | 8, 3 => 0x811000000000012100000000004110000000000000030000000000005000000000e10200000000000080000000000004000000000000100000000411000000000081100000000000000400000000c510000000000d5102000000000000700000000000010000000081100000000004110100000000061020000000000004000000000a100000000000000500000000000040000000000001000000000610000000000151020000000000000000000000000100000000d5102000000000000600000000c11020000000000006
  | 8, 4 => 0x800000001151020000000041102000000000000000000001081000000000002101000000000a10000000000c5100000000001210000000000811000000000002101000000000000100000000000000000000000004000000010110000000000000060000000149100000000008510000000000000050000000000004000000014510000000000061000000000002101000000000000400000000000010000000081102000000015010000000000c510000000000c1102000000000000000000000000030000000101100
  | 8, 5 => 0x200000000000050000000000004000000000210000000000000040000000101102000000000e1020000000000006000000000000500000000021000000000000003000000000610100000000000060000000081100000000010910200000000000040000000145100000000015010000000000021020000000081102000000000000100000000021000000000109102000000000000500000000000010000000000002000000001210000000000000040000000000001000000000000200000000000050000000000001
  | 8, 6 => 0x50000000006101000000014910000000000000020000000006100000000000210000000000121000000000002102000000000e1010000000000001000000000000800000001411000000000000004000000000000100000000000010000000000001000000000610200000000121000000000041101000000000000800000000411010000000002102000000000a100000000000610100000000000080000000002100000000000000100000001491000000000002102000000000a100000000000000100000000d5102
  | 8, 7 => 0xe102000000000a1000000000000006000000000000000000000c51000000000002102000000008110000000000000040000000016100000000000e1020000000006102000000010810000000000000040000000000003000000000000100000000000020000000006100000000001510200000000061020000000000002000000000e1010000000000005000000000a102000000010d10200000000000050000000000003000000000000400000000061000000000012100000000000000400000000811020000000000006
  | 8, 8 => 0x100000000000050000000016100000000001210100000000c8102000000000a10000000000061010000000000002000000000000400000000000040000000081100000000000000100000000811020000000002102000000000000800000000021000000000002102000000000000300000000c510000000000061020000000002102000000000000600000000000050000000081102000000000000000000000c5100000000000210000000000021020000000081100000000000000800000000161000000000081102
  | 8, 9 => 0x1051000000000041102000000000e102000000008110200000001451000000000006102000000000e10100000000121000000000002102000000000000100000000c510000000000000080000000006102000000008510000000001081000000000002100000000000a1020000000000001000000000000100000000021000000000000006000000000e1020000000012100000000000e101000000000a1000000000000005000000000210200000000061020000000000008000000000000100000000000030000000000008
  | 8, 10 => 0x115102000000000000000000000c51000000000081100000000010d10200000000d51020000000115102000000000000200000000000010000000115102000000008110200000000000030000000151100000000014010000000000000040000000000000000000000000100000000000050000000006102000000001210000000000000060000000081102000000010810000000001051020000000081102000000011510200000000c5100000000000a1000000000081100000000008110200000000000040000000000008
  | 8, 11 => 0x4000000000a1020000000002102000000000a10200000000c510000000000021020000000016100000000000000000000000000000000000080100000000000e101000000000000800000000000050000000002102000000000a10000000000000010000000002100000000000000300000001401000000000006101000000001610000000000000050000000000002000000008110000000000000080000000000001000000000000700000000811000000000085100000000008110200000000021000000000000002
  | 8, 12 => 0x21000000000081100000000001210000000000151020000000000000000000000e102000000000e1020000000151100000000000a102000000014010000000000151020000000012100000000000000000000000c5100000000000a1000000000000002000000000a1020000000006102000000000610000000000021000000000000004000000000a10000000001081020000000000008000000000e102000000010c102000000010010200000000000040000000015102000000000000400000000811020000000000005
  | 8, 13 => 0x15102000000000000100000000c51000000000080100000000000000000000000811000000000000004000000000a10200000000021020000000115102000000010d10200000000000040000000100102000000000000000000000000050000000002100000000000610200000000000050000000000000000000008510000000000811000000000012100000000000000700000000811000000000006100000000000a1000000000151100000000000e102000000000a10200000000c510000000000811020000000000001
  | 8, 14 => 0x151020000000081100000000000a10000000000000060000000080102000000000a10200000001511000000000015102000000000e102000000000a102000000000210000000000000020000000000002000000000000100000000801000000000006100000000000e102000000001510200000000000000000000000001000000000000800000001451000000000012100000000000e102000000000a10200000001501000000000015102000000000a1020000000085102000000000a100000000000a1020000000041100
  | 8, 15 => 0xa1000000000081100000000000000100000000801000000000000001000000008110200000000061000000000006102000000000e10200000000000040000000002102000000000000400000000c51000000000000001000000000000500000000000010000000000004000000000000400000000000030000000085100000000000a10000000000151020000000000004000000000a1020000000081100000000000000400000000c510000000000801020000000081102
  | 9, 0 => 0x10000000000002000000000000000000000000000000000000001000000000000200000000000010000000000001000000000000000000000000000000000000000000000000000200000000000000000000000002000000000000200000000000000000000000002000000000000200000000000020000000000000000000000000200000000000020000000000000000000000000200000000000000000000000002000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 3 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 7 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 8 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 312 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 191 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 191 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (6755283984164783441427662048866030967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95933__k11_aux

theorem PEqualNP.Outside.V_meta_95933__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6755283984164783441427662048866030967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6755283984164783441427662048866030967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95933__k11_aux.upper, PEqualNP.Outside.V_meta_95933__k11_aux.lower⟩
