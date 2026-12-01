import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102965__k11_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff00000f0000000fff00000f0000000fff00000f0000000fff00000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a00000f0f0000000000000ffffffffa0a00000f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcc00cc00ff00000000000000ffffffffcc00cc00ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0000000fff00000f0000000fffffffff0000000fff00000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfca0cc00fca0cc00f0000000f0000000fca0cc00fca0cc00f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a00000fff00000f0000000fffffffff0a00000fff00000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffc00cc00fff00000f0000000fffffffffc00cc00fff00000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffca0cc00fff00000f0000000fffffffffca0cc00fff00000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (20, 52), (24, 28), (24, 56), (36, 52), (40, 56), (44, 60), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 20, 20, 24, 24, 36, 40, 44, 48, 48]
def r2sG : List Nat := [28, 28, 52, 28, 56, 52, 56, 60, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26474987402268]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831e364a7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd3ffb6daf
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(20, 52), (21, 53), (21, 85), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116)]
def r1sG : List Nat := [20, 21, 21, 32, 33, 36, 36, 37, 37, 48, 48, 49, 49, 64, 65, 68, 69, 69, 80, 81, 81, 84, 84]
def r2sG : List Nat := [52, 53, 85, 96, 97, 52, 100, 53, 101, 52, 112, 53, 113, 96, 97, 100, 85, 101, 112, 85, 113, 85, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [76025574012000, 40773287764020]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc9f54962
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc000300030003000300030003000300030cc00cc0000000000cc00cc000000030000000300000003000000030000088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 74), (66, 98), (72, 74), (72, 104), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [10, 24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 66, 72, 72, 80, 82, 82, 88, 88]
def r2sG : List Nat := [74, 56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 74, 98, 74, 104, 112, 90, 114, 90, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [90340783175776, 55088631144504, 90272465182794]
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
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 28), (20, 28), (20, 52), (24, 28), (24, 56), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 96), (68, 100), (72, 104), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 20, 24, 24, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 68, 72, 76, 76, 80, 84, 84, 88, 88]
def r2sG : List Nat := [28, 28, 52, 28, 56, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 96, 100, 104, 92, 108, 112, 92, 116, 92, 120]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [26474987402268, 92549232222260, 53155926401080, 53138813640756, 96947278733368]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf477b17d
  | 5, 0 => 0x966cf63a965ff8fb6946ba642dd146e5
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800008888000088880000888804400440044004400440044004400462220000222200002222000022220001010101010101010101010101010101088888888000000008888888800000004400000044000000440000004400000202000002020000020200000202000011111111111111110000000000000000
  | 0, 1 => 0x2222222200000000222222231001100110011001100110011001100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x584905384705354605352405
  | 6, 0, 0 => 0x358405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0x7c7f09c7c39be0e03c6d0cc7003ff06000060c0000dff8000
  | 0, 1 => 0x3ff003f8e0f19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c5501474393e8eabeed1ccfadfffa690946dc8289fffcaa0
  | 0, 1 => 0x1480017ae2f1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x883076ed86e40b8b0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 28), (13, 29), (14, 30), (14, 78), (15, 31), (15, 79), (20, 28), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 28), (25, 29), (26, 30), (26, 90), (27, 31), (27, 91), (66, 74), (67, 75), (69, 85), (70, 78), (71, 79), (71, 87), (72, 74), (73, 75), (76, 78), (76, 92), (77, 79), (77, 93), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (84, 92), (86, 87), (86, 94), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 20, 21, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 66, 67, 69, 70, 71, 71, 72, 73, 76, 76, 77, 77, 81, 82, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89]
def r2sG : List Nat := [74, 75, 28, 29, 30, 78, 31, 79, 28, 29, 85, 30, 31, 87, 28, 29, 30, 90, 31, 91, 74, 75, 85, 78, 79, 87, 74, 75, 78, 92, 79, 93, 85, 90, 87, 91, 85, 92, 87, 94, 90, 92, 91, 93]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [25354388720156, 78130141535306, 78164366335061]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff000f0f3c03ffcf00fc0fc0ff0f000003f000ce03bf38f3c0dcb6cb6caffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa24fff5caf5f3c5fffcfaafdbfdbffaf5a245ff5c5ce5fbf38f3c5dcb6cb6caffffffa24a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (25, 29), (25, 57), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 20, 20, 21, 21, 21, 24, 24, 25, 25, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 49, 49, 49, 64, 65, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [28, 29, 28, 52, 29, 53, 85, 28, 56, 29, 57, 96, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 52, 56, 112, 53, 57, 113, 96, 97, 100, 85, 101, 104, 105, 92, 108, 93, 109, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [23472822039580, 84856026772576, 98051102105656, 54259732996152, 23472821788757, 23421213499477, 39943553758560, 53967760923700, 23284311416884]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 18
  | 6 => 68
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10a196db
  | 4, 0 => 0x7fd5ae987deae887
  | 5, 0 => 0xfc367617eda247d9ed1f0044ea556667e6171995e4f48643c7cf434ec59624628f6d71b07f2d664e7a62ea5273e0094d6be687505408b38b29312ce01403fdac118d3fde009c75d2
  | 6, 0 => 0xee23f47deb97e42ee637040ae04a872de01d00f7d7d784a2d0bfe6c2cf57856ec911c115bdc46414b5cae217b59ad30ab2eef805a8e289bea418ba4da38004c09ff5a5989ed4e4ef9d952cbd959baac09573760190afef778c700fe185f13fbb8562927683418e948338156981a30468812d86d27df7bdbe7d69107976eb40fe731587a76fd08d8f6f59a2026cd05d226c33cb6a663b838f61ae21e0618300215b719aa55ae2ed6059897e2457f7917056afb06e554b315245c5aa03458b199e3e600d323b42634e3ab3b60937035b0b345f24ad3312b0312b192e342acebefe2a501cba230fc9071818d50e0efb36e108930b1b05e6eda104b6b3e704958a0f
  | 6, 1 => 0xff3036b2fea1896df56a379cf391662b
  | 7, 0 => 0xf36265a2f0d71c25f0619e8fe15f7ebed61221bdce189fc0cdd223a0bdf27411ab927ca7a916c3b2a3933c6a8b6345508b1f343282fe925773bf584e7330ab097225d74b66f7d17c62c57de85d899d495588ceb14f5118b42b929a8120e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc00000000000000033330000333300003333000033330000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33000000330000003300000033000000cccccccc8888888800000000000000033333333000000003333333300000000cccccccccc888888cc000000cc0000030300000303000003030000030300000
  | 0, 1 => 0xcccccccc00000000cccccccf333000022220000333300002222000000cc00cc00cc00cc00cc00cc00cc00cf32200003322000033220000332200000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333000000000000cc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222
  | 0, 2 => 0xcc00c000cc00c000cc00c000cc00c00333300003322000033330000332200000c0ccccc0c0ccccc0c0ccccc0c0ccccc0000000000000003333333333333333cc00cc00cc00cc00cc000000cc0000033333333222222223333333322222222c0c0c0c0c080c080c0c0c0c0c080c0800003333000033330000333300003333
  | 0, 3 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c33303330330033003330333033003300cccccccccccccccccc00cc00cc00cc0332233223322332233223322332233228888cccc8888cccc8888cccc8888cccf0303030303000003030303030300000ccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000
  | 0, 4 => 0xc0c0c0c080808080c0c0c0c0808080830303000303030003030300030303000cccccccccc88cc88cccccccccc88cc8b3333333333300003333333333330000cccc000000000000cccc0000000000033330000303000003333000030300000c0c0ccccc0c0ccccc0c0ccccc0c0ccce3232323232323232323232323232323
  | 0, 5 => 0xcc000000cc000000cc000000cc00033300000333000003330000033300000c8c8c8c888888888c8c8c8c88888888b0303030303030303030000030300000004400440044004400440044004400440000000111111110000000011111111cc00cccccc00cccccc00cccccc00cccf3333333333333333333000033330000
  | 0, 6 => 0xcccccc00cccccc00cccccc00cccccc033333333333333333030303030303030ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333333333333333333300000000cccccccccc00cc00cccccccccc00cc003030000030300000303000003030000cccc888888888888cccc88888888888b0203020302030203020302030203020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8604540840034
  | 5, 0, 0 => 0x861050d440083c7508e2401d42108547550210021424c020754821001d4218900350862511d42245403518914f0d42384147508614d0d42309007508624b0d4a2402075
  | 5, 0, 1 => 0x970081d425891475
  | 6, 0, 0 => 0x86709007608620b34764821853476502184148609f240207609c245407619c2453c76086785207608414020764821892c7608915b407608671d147650219c24560862456c7608625a20766462582076
  | 6, 0, 1 => 0x50218520d618a245207608626620760861002076942189147692324520760021891435084148407650218920b651208624561841483c7608984840760a22452076086389147608626120760862458076
  | 6, 0, 2 => 0x8626c2076086245ac7608520d407618520d3c760a914840764821890076086245a87608920b40764822454076086a45207608630914760a324020760a8240207618920b3c764862453c760862459c76
  | 6, 0, 3 => 0x48218914361890083c7608624854762452103c760021002075086248c8760867092c760b118914765021890086502245210650624520f6086245c076086148bc7608600834760ae245207608626d1476
  | 6, 0, 4 => 0x861082c7648218414760862602c760890084076
  | 7, 0, 0 => 0x862761481dc27c6245207700218520d1d821891483c779021891481dc00862482c760120862451d990862452077086d491481dc218914840770862456081df408624520770021841481d82189140207700219c2451db30862452077
  | 7, 0, 1 => 0x219d24520770868c91481dc2a0624520770021890081d80089148407600624520f1d82dc6245207708624520b1dc05021891486
  | 8, 0, 0 => 0x862452076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff80000000ffc007e0007fc0e3ce01e1e07ff000000000780c1b2d00000000000007ffff800f1b2d000007800e0000000007c
  | 0, 1 => 0xfffff800007ffc18007e0006700fc0ffe01f87cf1800700007f0f1c31fe1e1f80000007e000000f03f001fe0783c1b2d71999672
  | 0, 2 => 0xf03c001e00783f18007e0007f0f1fffffffff83000007ffffffff03f000000780c1b2d7ffffe72003cc01e1e073003ff81fff803
  | 0, 3 => 0xfffce7fe1e7fff03f001ffe783fffff81fe0783f1bfd71ff97f3c1bfff1fffe730e00001e1e07c0e3ce7ffff87f0000001e1e000
  | 0, 4 => 0x30c01e1e0720e3c001e0007ff1bfd7ffffff3ffc007ffffffc000007e0000000e0007e00007c0e3ff81fff87ff1f3dff9f9ff2
  | 0, 5 => 0xfc007e00007cfe000000007fcc1b2d71f9f6720e3ce0000007c0e4028e00680c3e4d28000018df03ff81ffff83ffffffe0007fc
  | 0, 6 => 0xffff07ffe07fffffff81e1e07ffe3fe01ffe7ffffffffffff800f03f07fffff83f1c007e000780c1b2d7f999672003cc01e18073
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffc9555840ffd447eaaa7ff5ebce13e1e2fff414024aa0797ebfbfc9555840a96bbfffffd28fffffedff5fd75e94412a0a2ff
  | 0, 1 => 0x56944000002d7ebd047eaaa77a0bc0fda01f868f794474aa87f7a1431ec1e1d00a96bbfffffd28f43f025fe0797c3b2d71999672
  | 0, 2 => 0xf43c025ea0797ffd447eaaa7ffa16bbed5f5d000000036aaa7bff43f025fe0797ebfbfffffff7a5ebce13e1e2ff002bb81555800
  | 0, 3 => 0xfffce7febe7fffc3fa37ffe7bffffffedff5fd7f7bfd75ff97f7c3bbff1ddde725ebce13e1e2fffffffffffffff0828a13e1e028
  | 0, 4 => 0x4ab8e13e1e27a5ebc413e0a2ffffffffffffffffffffffffffffa94007eaaa528ffd447eaaa7ff5ebff93f5faffe3f3dfd9f9f72
  | 0, 5 => 0xbc045a00a068fe94436aaa7ffcbbaf73f9f67a5ebce13e1e2ff084028a0068081404000000085f43fba5ff5f97fffffffffffff
  | 0, 6 => 0xffff47ffea7fffffffdbf5fafffebfe37ffe7ffffffffffffd68fd7fbffffffbfa14006c0a0500ebf2d7fbbb77a56bcc11e182f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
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
  | 5 => 16
  | 6 => 64
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf4c3d99c6d0542ebc1c950eba4b853a908e06e582804fca78be7099789157ba6e99d7ee6e17243b6020b7944ec791453d1d8f6b3ac6466010b38c7c01197b29
  | 6, 0 => 0xffc21ea2feaf2b45fa0dd59ef23c4207e863d3c4e7c56f77e269e89cdc29082cdbd7da04d7ca5fdacf54cf51cc8fa5d9c812d1f5c3e03a50c3c59946bff9652cbdfba902bcc574f4bbf9d0d5b598b56bb4cbf2f7ac51a728a455e3d3954d41449245cfde83c2cd9181c111387fe7a43979d3d581746d3b22731430b772169887704d92e66fc6b7e66e8678806b6a8dd4668cf683664389235e11e71a5a72ab85500a0f0c46e1023444bcb20b3cc3300e3c5dacc6397ce6d236046beb34ca3c1f322547563178ef1d2c07dfb328894ab42516073023d79c1322abcf352253daa82184be2c2034d4b71b4021d01a3d0cf511f60a430c33af110b3484ef06a8ad42
  | 7, 0 => 0xfe062aa8f476c5d5f2c48082d19c27b9cccb0285c3e03a50bcf88b7eaa938d879b78a86890b8d5e99041d7e28bf79fb687b8ef6b7f48a6dc68cbee9b5c54911350560ced4962669d459f7b623979f2f7328aca9e3012a4f71a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x600842000000000400000000021040a00842000000000600842000021040800841020021040a0084200002104080000001802108000084102
  | 6, 0 => 0x8000610000028400000000200038400000000000000004000210000200400000000000028400000e10000038400000000200210400000000200000000000000200000004000000100000004000610000000008000000200210408000000000000004001210000200400000210000000000000a100
  | 6, 1 => 0x8000e10000018400000000100000008008410000008400001210000000000000000100000008000000200200400000000000000000000000000210400000a100000184000000000000384000000002000084000000000000484000080100000000080084100002004000000000000000040006100
  | 7, 0 => 0x2000000000000001000000000000001000000080000000000000000000000000000000000001000000000000000000000040000002000000000000000000000080000000000000080000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 72, 74)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 28), (13, 29), (14, 30), (14, 78), (15, 31), (15, 79), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 100), (69, 85), (69, 101), (70, 78), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 104), (73, 75), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 76, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [74, 75, 28, 29, 30, 78, 31, 79, 28, 52, 29, 53, 85, 30, 54, 31, 55, 87, 28, 56, 29, 57, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 97, 74, 98, 75, 99, 100, 85, 101, 78, 102, 79, 87, 103, 74, 104, 75, 105, 78, 92, 108, 79, 93, 109, 112, 85, 113, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [29786457519132, 78267580495200, 98041676314720, 94889909242396, 78268048367690, 91358707194965, 94761060229172, 42151200503136, 23472855725596, 98076774260792, 56175376021556, 84761969975381, 28957528896796, 97956717218332, 94756026399072, 84856060458592, 98059692040248, 56191446424632, 25491827674652, 84856125672032, 25491924607028, 94777434780768, 94915341595733, 91359108423765, 29889976081464, 78267580488778, 83760910121312]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 167
  | 7 => 1096
  | 8 => 597
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x6726051766f8971d63b6a3d763585ae4630861a462aca871619a03a26145a1d75e29367e5d89965d5c1be8185a075214597edc38597c3baf591270ca585bed0c583d7cdd582b7bce55f236df55a3f941558d89a15340e4655164a3b94ff715634f5865c34daf9b284a219f0048715708459a87c443c7a52542c6379540b2543e3f77e2873ed88b2f3de5acac39bcc4323701c37136d08c1135ea11a83561095233c843563185c4932ddb841f29209a8725d7aa53235e716c230e02b41f62e1ca1e26332d1e10c3141e040e411ddcf91c1b7c3d8a18a5ed3b17f6bf5a17e44be1156015d714f69d0b101fb9ab099d46b008a8630608175e0207a236cc06b4c6d0
  | 6, 1 => 0xc03cb864ba880a7fb96108cfb89c1280b876796bb7c8712ab6065c84b4e98c9fb2ce70f7b12a4c48b06512e1afd7f576afa5c1f4add62ed4adb63f87ad6b0265ab2cf01fa81b107fa76ec255a63d4067a5254f3ca43bea34a2ad8a8f9cbe6cb79abcd2dd99b9ecad996bdf4c99469188985c7c3c9595dd9f928d4486910f91e98f931ea38f342f998d50a6ad8cf978fa8cdb9e198ba635cb8a7261948914ae4d890e09fe88401cbd881b23bd87e3e4d684e8e3e684ca8f3f82e3e516820d69f2817694b0815dfc68814ec4ac7ff417aa7e36f01f797c3ef1796e947f7889620275419aa87341870570a76c156f9992346df56d856ddacbff690c891667918f32
  | 6, 2 => 0xff3eac63fe241fb6fc9e3708fb8a9c1afabcb9d5fa1e4ffdf4858909f30b4596f2713393f1cfc59ef0eb1e4af0aaccceef8673c7e8e3e58fe8a69d51e704dad0e5723185e4e29818e445ac0edff34b7adf4548b4dd388ccbdcfd423ddcab9879dbd0d86ad969711ed9206c68d8de8b48d755cef8d5aad018d28b3db9d27cb8bed2690e5cd132717fd12d4ba0d0fa0574d0505f8dcf073d60cc8782cb
  | 7, 0 => 0xe150fb00d943bdc0d1cb5990cf346770ced781e0cb1462a0ca2e5a90c33e2950c22cb6f0bda75390ba052fb0b37ca880b0bcbd80ac3c2f00aad3d6d0a91bd830a57795009f9d99409e9056909e8b8d709e815d909cbe13e09928d3a094af26208de5eac08b4d95c089a90f10898c72f0894db8b0891d3ec086cb65f0789692e072b8fbc06e6a5af067b72fa06477c6805b0d54a05a15f60053c6ec705356f3f04c274a2049854cd0453a716042d1db203d7999b03747a5c034829b803037fac02f1115b02d6b59702af43b6029be8b60268c7ad024a685702225ac90218019b0217f6ea01844485016eee090139acb0012c01f600babb9b00a9a47500957acb
  | 7, 1 => 0x1e8a09ba1e22fe391e0eed781e01f7391def9c091d5f1f341cdf080d1cc097de1c98c68b1c402d061c1b4f211bf5e1041b8667f21b56186d1ae00c811ace148f1a5e9e631a10a4a219e1f3a119c2a232194dd8bf1939f47c190d62d619011df918c4be3a18b82046188ddd57181c0ca317c28e8f1775f570175e0d3117291e9616658c1a166030cc16266467161f05b6158ea45c157ca56d141a99be13db80c413cca60e13870ab21381e76c130fd46b1302902812d43c901248e20b1217d09b11b08d6d11949130115b7150112d10cb1101aadf10ffcc9c107ee145101fb9ab0fdcf1730fd4a5750fa57d720f4dab8f0e9ae28d0e977a600e6fa2b50e3120a6
  | 7, 2 => 0x2e2d98992dfeff862de1a7bd2dcef4e22d457aa52cc663a72c46766c2bf82b272bebff812bc41b672b895bc02b18875c2ae907422adb17f52a6b02b429e348752970dfbe2931c029292c36b028c82b4228b5ac2028a03c07289969d028453d972839bed827db75e5279c0d67278b7ca5274327e327085b0225d7aa5325c8bcd825b64e9e255e07d7253bc92c251ff9a02457c97323daaaca23d791362351a01d233bb589231151c22304fb0d2303c0fb22fa8dcb222f34b621f97daf21e8668921833ea1214d3cad2141864720cc784520a3fdbf208cfc25205b4efb2014f6c61fdd55ed1fca32a51f93c0b81f8615fe1f72cf5a1f0ebbb21efb0e661ebb6f22
  | 7, 3 => 0x3dfd546b3df1af803dc122773dbcd7213d6d90453d2176a73cc63f523cbe34743ca71c6e3bc6ce883ba5cbe53b8dcaae3b0164463af7f12a3a7944eb3a24e77839f0f12a39f0b0df39cae2fd39c9e25339c4b5a9395d73d23927368d390150a337f4cfd036b1274836ae235835e429ae35595bd23515a6b63511e8b534ceb49e34c0a980349c32e33449995d33f944ca33b5372333a2557d33153461328181fc327dfa0532385ea9320abe7131ac721c31a30c97318250eb3164e7e8315b24cc311bb38730c1874830833300306723463020404e300cc547300a00b02f81dc8a2f4f3ae72f30353c2f2bfe132f1cdf502f001df12ee83a8a2eb9c2762e548825
  | 7, 4 => 0x4d9eef3e4d974eeb4d9065bf4cdeec904cb89b3b4ca8ccdc4c9e3ebe4c4c2cf64c04f3214bf6ce9c4be9b81f4ba9c4c84b5bdbda4b526d134b4b224f4b0bb0284afb74aa4af7ca634aa28d5949dd75b7498c6bec49680422496638ed495953bc48471d16483e998a4836fc754767001747518ffe472ee203471a17ac46b64bf346982691466de167463b9cb04603dc3045f9afb145f6b3fe459003fa44c5664a44390ab2436df6ca434e2aa4431e5fe6428bfec1425cbab8424d1e51424ae69e4234e402422a4e42421de7ee41ee1c4e41551bd7413f7441406ff8b6406732c93f2e5e1d3f0ca2f23ec585cf3e4a5b243e453cd83e3769f53e2fccbf3dff59f2
  | 7, 5 => 0x5c03a08b5bf5f1cd5bcef71f5b7021465b3fd6e45b0364165ae63bb05a9addfb5a3f1ea55a170aed59a76ea159936b9e593190ac5821f3d657efe95c57c407de577b60b057105f8756ab2ee3566de4245644c5d0563011c755e5f96d55d15a34556ef3b3549a85505463fdb5541639a453d021ab53b74a9a5374d844536a91e25342b96e533f520a530a146a5300cffb52f646eb528bda6c5263eb3152374711522f72ed520bfec0517d032a50da0ef25083e392503ee005502950cc5025c54b50163bdf50145d9c4fd735c54fc6afea4f52bb704f2f8ef04f1479844eff78564ee0a3f94e13becf4e04f6154deb255e4ddf04e94ddd520a4db234114daf738d
  | 7, 6 => 0x6bf1dd566be197186b7f01cc6b40a50a6b12ba756b0090816ac05b686a5d6d8d6a34abbc6a0a68cd69fc76466931d896690c891668f20d4768da98a768d99ab168c92074689060b3684b1c9a68493ead6819581967f8662167f50e0767d199da6747949567429e446730a590670364cb66e9484066c92d0466b815de65f834e6657a267a6566451d6546d6d464e4a61b64c51370642cf16c63f6989a63e896a263945c116309a56b62f2ad8e62d1bbfe627e3655627501436252acaa614187b86137a5486119dcfd610e0eaf60fcf7895fc99ec35f57bf115f4173ee5ef794da5e5e39bd5e0501665ddd122b5db06e0b5d448e255d378f395cdf973d5cb9cc0e
  | 7, 7 => 0x79decae479bc33b4799058d57938e2397911f3f07907e91678dd57c778d828ae78bfb35978a437e77884e67878804a33775abe127718fa16770960d0769aab27767c4a657678ce5c7671f94a75eb62dc75ad674975997a10755bd6f874ffc07c7480cfe873ec8ea573a2ad45737609257372886073364a8e7321822a7318b35072e9199272b1571272395a8871f0a60171ee1d6671c9719671b223f271483d0f713c407e71153f28710571fe70bbaed6709c30a4705bd5bb705a60a2703e3a6a6f776f6e6efde4a66eaed9536e93a4626e6c0d696e3170506e3149cd6e295eb96e1286a16de78ef06db19ede6d97da976d61a6ed6cf638bd6cf2899a6c11d755
  | 7, 8 => 0x89f3052f8914ae4d88de689b8896af0c884a06e7883da61f883a1e2887ef607b87741d358761b756875cc5a7875bae16874670d28653a9c885c0b9b6856969d584b01284848f9194847892e484514fa883fe0d7283bb23a98395fa12836a57f883276b4f82cf094782c48793828287ca81bd6e2381ab1ba0818950bd80e6c36080acc0b28090e31c806297bd804ce90d7fd1139b7f7b8afc7f40b9957f0b25807ebd748f7eaf71887e8e2aa37e0913087dd0fff87d13eaf27cff4c067cd4847c7cc47f257c8e66227c09507f7bf5e21c7be6b32d7bd4fcb57b57b2a27b2246947b0c71ee7ab94d377a8977857a8277b17a804b167a4792bc7a290b277a280e45
  | 7, 9 => 0x9810e8aa97c46bd097bb0c79975b89c197558bde97363a6f97332a1497047a5c96ffd3bf96ec295d96c84868963086bf962e593b962047219564ff679560a453953cfee29537cc96950e8f5a949cb6d3947a2f1c94750ca293ff3e4593f85ae693f38e1893ce17f793cbe0d2936090b09329b46892cbdb9a929e47d19254013c9248a43491a06b6c916f65b49162ab09914badec9126fbd29110daea90faa97290e9361a90d4fcc89079741d8fd9e90b8fb89bdf8f6d02cd8f5371058eea1bbb8ebddac68e8f31768e756af48e441ff08e1477308dc931fe8db4a66b8d580b3b8d289ce68d20592c8c492e8e8c41e57f8bbf66068b333b408ac96ee18a2888ea
  | 7, 10 => 0xa6b712faa696b787a6572f44a5f12649a52e01a8a476667ba3f43a8ba3e62296a3d9a470a399762da2d4b0bba2c6791ca2af6169a2836283a269bdb0a1ff49c0a1805d3ea08d7b9ca06a69f0a03607f4a010f3e09ffe549f9ff356169fdc60179fd19a899f7181e09f59dd809f56dc099f1e984e9e8267929e4535ad9e176ecb9e0341399d6834e89d5946cc9d39b84f9d1992669cbc98229c8253ef9c2a058a9c00885b9bd8e9f99b8654d09b7673659b196dfa9b08f7629abc16a09a552cae9a3f7dfe9a16eac299d39a8b99c3a88c998e81dc998d9e2a9969f8b998e38b8d98da5f1e98d1323598935c5e9886f9ef9856b995984822e49841accc983e43a2
  | 7, 11 => 0xb3dd09e5b3bfe351b32dd002b2f71c90b2df2d80b2b73e45b2b0923cb203ce36b1ea7882b1c24a7fb08b6749b05e22f7b050b63aaffe681aafbc9d27af9c5338af7c2f46af750a15af533944af52cb6aaf2f93d3af2ac814aecd5a69ae96cd4fae25113badc1bc9cadc0bf04adbe34a5adadf519ad789949ad49e388ad3a037dad166f31acc4bd5cacabc3d2ac9d4b7eac82173dac5bd2c7ac2d1129ac124d99aba21d90ab4cffe7aa9420a4aa706fdcaa2558cda9f54c86a9f31830a9e134e3a9be5ca7a999d69aa994c2c5a98b533fa92d2baba92d13a9a8c8c70fa8b2df49a833ebf6a8069e47a7df69cca7a34756a75597eda74de5aaa71f7285a6eefa16
  | 7, 12 => 0xc0c3d1b8c082a4b8c04b1454bfdc2143bf83f7c1bf6b2baebf40bc43bf3fd4d6bea16afebe8be309be4758f3be3080c9bdf972cbbdd57c3cbdcc3961bd67066dbd3de92cbd339cbebcdd7662bccb9742bcb49530bc6486b8bc5c52a1bc315068bc21c0afbbc3745abb7901bcbb70eca8bb45ae94baae640cba2102eeba0d184db9944523b954e260b94cd0e8b9375b9fb908a40ab8d73c9cb8d0c4b4b8adcae5b89a4bd5b874fc83b845b87ab75f0935b6fad843b6c626e1b6c11026b6a0808bb60cddb8b6065c84b5f18713b5e996d6b5d52153b5b8f130b57b861fb56e394bb54488cab530286ab50de9bfb50cda0bb50a61c8b4b86120b48073d6b4098ec8
  | 7, 13 => 0xce2061b1ce16b383ce0af198cdd54932cd2b7e07cd274301ccb985a7cc88d239cc731093cc709eafcc34ea2ccbc5e90bcbaf31f0cb761153cb64243acb56767fcb4a570dcb37e1d1cad384d9cac3a190ca8a5dd7ca5ae829ca3cf40bc9f7080bc945605bc8fa492ac861f688c84616bcc825cba5c81d73e1c7acca24c77b0414c6ac3bd8c616139fc5ff39a1c5fd5b5ec5f63e88c5eadf37c5c6048cc56d8e55c537b917c5186684c4f0cb8fc4e94653c4cca68cc4a27a40c4852277c47e3942c465a25dc43be9b6c3eaac78c39d3cfbc398714fc38757b6c2a73ab7c291ca9ec28f7a3bc1ef4465c1dcdf04c1ae1c07c18604b2c17e92afc1609695c148890a
  | 7, 14 => 0xdf0f2d53dee69a17de50faa1de0c226bdd749ccbdd455094dd29083cdd17d239dc9f5b07dc8abbcedc71d6f2dc4e494fdc185a64dbbbd8b2dab666a9da9ae5d0da655b93d9ec8cf9d9c529f5d969bdaed9653f2fd9521e35d95125ffd944bbf7d92b7bc2d8726130d7ee592bd7835ce7d74b9fccd72631afd723b091d6f70c71d6e5f54bd6cf9d79d66a4724d61e9a62d600ba5dd5e11923d554ec4bd4d97a80d4a2d4acd486754ad46da0e1d42cda16d3c5372bd3bf3db6d3984e2ad387fbd7d3208cfbd2ba8ec5d275bea4d1f00881d1b12bfdd17164efd168923cd126340dd11194d4d0af28cfd045cd86cf765337cf007eb0cefcf6b9cebd5b67ceb75b5d
  | 7, 15 => 0xef63cd83ef505835eefe3d26eed6e28beed4678eeed2b9b3ee936416edfdd0efedb1d2a7edab5e4fed94074ced828e9eed30e0a1ed11b001ed003f12ecf25e92ecdf4bdaeca9b022ec953893ec1a5c24eba62559eaa5bfdcea5c4ebeea58daf6ea2a57a9ea14b0c9e9f30323e9dfdecfe984d8d0e8d21754e8a85c02e83190e8e7c77049e7962871e7911db5e776ca17e734feb3e6cc7cd7e69d1a69e5d3c32de5abbc3ae59a7714e575d4bfe53cb0e6e4d3fea7e485ba91e4721336e43dce63e41a6e12e3e5fccbe3d08cb2e35992b9e2ecde1be2df367fe293de15e238abade20967a4e1db0a1ce13de105e0f8803fe0e98e43e0560425e02fe6a6df565032
  | 7, 16 => 0xfd8d0b63fd44abd8fc671ccbfc5978d2fbf145f8fbc92630fb9fd784fb3c0fc5fb3a3182fb0291e7fa88a085fa7ade33fa6d2ca9fa06cc4ff9dc8960f9ceb346f9494da8f93ef24ef9335969f8d54773f8aa079bf87c35dcf874c9fbf86e9ce7f86b858cf7fd7f57f7f60feef7e68bdcf7cea0c2f7b43823f7aedcd5f70d37abf6f0d14df6c39d6ef6ae2d55f5c285e8f52ec368f51b9b1bf4ba3161f4a67251f48dc47df47d0dc4f44badfaf447d024f4216b0bf3ff4328f3e65ab9f3704b79f3667ca4f33ec79ef2fce8b4f2f19ae5f264f621f25056e8f23e7812f1e2f5d1f19ff405f0aacccef0a15c78f0771b39efeb3a30efd50b66efc2e8cbefc10a88
  | 7, 17 => 0xffa9fa39ff8e117aff3a73d5ff07581cfed634b2fdd85e3dfd9c6aa0fd97ee0e
  | 8, 0 => 0x211ed87820d44a1520413c611f62a8161f598dcd1d6b14241d29cf891ca7503e1bcad3701b2c93f61ab0bdc01a69146e19cec22119adf713191da05118d249fc17beeb921783eafc168f19c116410bfc15ecdf7b155b231b14e4c638144d75e413e066d313e03d4013d5d67113b0aa691398ef5013525e141344524f13172ba7127e084312621fea11afeca810cf47f7105fae6e100ddd370e6e27760cf90b1c0c3965cf0b0609310abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d60a1983df07a8ecb80703f3cf06f8520306e1b524048b09aa03c5ab72039fa6b5030b9f2e02b2e7c001dbcf0801701e9d0163536b0028e6e600274461
  | 8, 1 => 0x379bce5137839df33758d8c136703f89360b2631357b3705351f4ba5351f28e73517af4534a6bbf3348ca95933fa8a6f33dd33093380ffa732624d2e326090e23229cf8a321af59831e4c1ee3158e5f730f8a76830e2f8b830dfb2f830ba657c30672346304d10ac2fa0f73f2efb36e42eeb9d9e2ee480802e5e87332e33970b2d8fa4172d5db3a82d194d4a2d137bb42c54b4db2c05ae5b2b7606152b18875c2adb030f2a23fcd82a134ad9299e18fb292cd5a028f77bf628e43b1e28d3e307283e128926e769e826516308263c19f42629e4ba2603f20d25cf8ed224b7414724582c8423c3d3e6239cfdf322e5603922cbe4a522643afd21fceae3216a7a5e
  | 8, 2 => 0x4fd860234fb656414f3dc68f4f23b3f54f18773d4ef8d9b44e0283ef4d2c78994c976bcf4c5c6bea4c3413564beff0934bda97b44bb054c54b7de2204ad6c4c94a80849f49d14abc4982a83a48ecdfec48c49ed04881287347aa86504750e8494747e7a8462e36a1460f732745f6b3fe45d30e8d45c4a49d454ab35b453a4809451c491b451b37f9451304ac44cc331244542e9c4424224d431145a44273a13c41bedf3841579f7d4129e34b411db98440c24e1740bb73743fa2db913f6bf1183f565a033f3c68383ea9d6383e70b6583d0801793ceb48163c47a3c83b6409d339def1f939d18c613969f3d6394fb8b4392c4c5d38bf936638b5980338334b8d
  | 8, 3 => 0x694327da68cac957689a8b9367c3833566a00faf6633c4bb65a3f96a65a071736589e6d0655ad617648b31c76341849a632f3cb56256236e6252acaa6176ff93615cecf961437d3a612176f45fe8db155fdbcaf95f9c88fb5f09e6af5ed814615ec4e5225e46c38d5e2929975e10b92b5d2be6265d220a4f5ccd19515c99a7b05c6d87de5c2fe5c95bbbe13e5b9c324c5b104e755abc8ed05aa362225a659f515a2ad2705a10bfd659e3bf54595bcad858afec9557f54dac56dcfc745627727b55b5695755802c59555817c9551c322b551bf51d546fb41b5464510053af9a6d536d36bc53580fea52ffcd5b52f4ce405297923151b693ab5148bef55024b853
  | 8, 4 => 0x7edfe1557e29b6107e29734e7dbe67387cc8d37b7caee35a7c6652a27c29ac4f7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47adff66a7a8977857a74076c7a72d59579fcbc3979eed83c79eac4a479e8677d79925e63799058d5796de2c778dc2667781bbe887761408c7703944876ccd5727610422375ae762f75a338447433b9e774202eff73f2d57473d6544573c806ee733d97b7731551ac72b08f1671e3484c7159e163712eded371246430709007b3702538916ecdba586e9f6f316def1a866ddf391b6dc9ac696d7021b16c7230226c21c35c6be59fe46bd100ab6bc50eb06ba28d866b6945db6a971b2969f4777369a020e9698745fb
  | 8, 5 => 0x9af4a6149ac5a49b9a6434249a412a469a24df759a1ae87b99eba47299d191d8999d40fd98ede31198a02c33980b978697a08bf0971b78fa96c7ac3d969dce7695a94f0e9570bdbb9430861d93ef512a9258643392251e76916cbbed913ca0a890f3b9b090bb5efa9016997d8f7e85b78d3fc2168d217f1f8cf5db518c2c63ac8bfe1f158bd5dd3d8b313f378abc432d8a80765f8a59084f8a2e6d01896c6154891d8b73890870db8900296988f3d1a288d9bf08887fc317878f7c00873abcfc873a7812862c0e7885f394f385a5fba6855fe17684554d618379858d8338b34d81609163815e91d7814eb24380ffc97880bf2f298028538a7fc58d287ee8f9c3
  | 8, 6 => 0xb8a6039ab89cf869b88be143b7f3667ab7304f88b6e81122b6b87180b6ad522db4c678f3b428e0a8b36f1e86b3294770b2eae545b2de2e72b2c3d893b2716118b1b07a29b12b8a76b0ba412eafe6373aafb0dd90ae9e95c5ae97cbcaadeac070adb40031ada8e087abb93d63aba938e9aba72f48aa2928b5a9167427a8fc6209a7a52599a7a34756a7325707a69ea38aa6132c8fa53e5d47a5131d6fa4dddfcfa4d49b60a46d1040a437b696a2dc573ea2bcd0bba22ad984a1798e48a1227608a0580e3aa01ea3699fdffdca9f7083209ee876949eb37de09e80c2f39d7dd3be9d5b548d9d1eedb49cf57c319c8471599c8387569c702a6a9c5450049b3bcf87
  | 8, 7 => 0xd64c5e49d5d1d8d7d56a2110d4a2d4acd4289873d4029aa7d303e22ad1a4df00d170931fd134612bd0a58c92cfa4cb5dcf7e006acf2a06eace984a8acd8669b3cd1d64afcbfcd68ccb64243acb56f0a8cb510693cb4a5d35caa8a944ca78034cca58b1ddca247a61c95ae30ec954b4f9c8ddcc02c8056c20c7bf2e41c78ef939c749d4ecc5c05a0ac5abd254c57678aac520b378c50d2899c4c3a943c4852277c4724e40c404d970c397ce49c28f7a3bc25b793ec24a4dcbc1c7c6d9c0b1d38bc01f313fbf6ba5fcbea0b357be9151c1be3cff8dbd29a123bceb6dddbc61b383bb314856baf6b536ba7e2584ba6412eaba193071b91fb8a3b917cd8fb8fca74c
  | 8, 8 => 0xf5fca222f5d284e5f589f083f52ca743f4ae1d67f4a87c20f43ab31cf3a764faf2d80fa1f2cdd8a2f2a17b2cf16dda4df0fa02bdf0ed0e96f02010b5efd70c9eef56e089ee9ef714ee936416ee5c5056ee573222ee40ed3bed235708ec02065ceb9773f1eb6e52dfea5ac554ea1cb7a9e9ece1f0e955a311e92f5526e7b46f4be7ab06f8e7a23e5ee6e25abfe646e807e6351d4ae60659a2e5d309aae5b3348ae5439b84e4ee52bee48b24f7e3db6be9e28d7487e24d3f82e152439ddff6d8e6dfae7212df7e4a35df632782df333469deea97d0ded08536dd836026dcdb46dbdb9cc1d4da3bba91da117184d92f797bd8bf007fd8a058a1d86244efd7575791
  | 8, 9 => 0xff958801ff8781e4fea82cddfe9888c1fe751494fe1aa226fde618fefd7c02acfd23babefc53be82fbfa4a8afbb7c077fba678c4fb8c9ad2fb688e2afaea3f8cf9eda84ff921b10ff7e6fda7f7c4f1aef7705476
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfb34acaf8ac905a35abfe9dd5aa83b7faa11191f4904481bd867a8758823aeeab7be7163e6aa615616992b6f75c4f4d0e5c19f3644d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000faaa0000ffff0000faaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000ffffffffaaaaaaaaffff0000aaaa0000ff00ff00ff00ff00ff00ff00ff00ff00f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xfcfcccccfcfcccccfcfcccccfcfcccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000aaaa0000ffff0000aaaa0000ffaa0000ffaa0000ffaa0000ffaa0000a0a0ffffa0a0ffffa0a0ffffa0a0ffffffff0000ffff0000ffff0000ffff0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 2 => 0xfffcccccfcfcccccfffcccccfcfcccccfff00000f0f00000fff00000f0f00000ffffffffaaaa0000ffffffffaaaa0000ffff000000000000ffff000000000000ff00ff0000ff00ffff00ff0000ff00fffffffffffcfccccc0000000000000000000fffff0f0fffff000fffff0f0fffffffffffff00000000ffff000000000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f555555555555555555555555555555550f0fffff0f0fffff0f0fffff0f0fffffffff0000ffa00000ffff0000ffa00000ffaaffaaffaaffaaffaa0000ffaa0000ffffffffcccccccc0000000000000000aaaaaaaaaaaaaaaa00000000000000000000000000000000ffffffffffffffff
  | 0, 4 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff00ff00ff00ff000000ff00000000000000ffffffff00000000ffffffffffffff00ffaaff00ffffff00ffaaff00ff000000ff000000ff000000ff000000ffff0000f0f00000ffff0000f0f00000ff00cc00fc00cc00ff00cc00fc00cc00ffff0000ffaa0000ffff0000ffaa0000
  | 0, 5 => 0xffaaffaaffaaffaaffaaffaaffaaffaacc00cc00cc00cc00ff00ff00ff00ff00ffffffffa0a00000ffffffffa0a00000aaaa0000aaaa0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffffffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffffffffffaaffaa0000000000000000ffff0000ffff00000000ffff0000ffff
  | 0, 6 => 0xffa00000ffa00000ffa00000ffa0000000ff00ff00ff00ff00ffffff00ffffffffa0ff00ffa0ff00ffa0ff00ffa0ff00aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000f0a00000ffff0000f0a00000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffaaaaaaaaffffffffaaaaaaaaf0f00000f0a00000f0f00000f0a00000
  | 0, 7 => 0xfca8cc88fca8cc88fca8cc88fca8cc88f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffaaaaaaaaffffffff000000000000ffff5555ffff0000ffff5555fffff00ff00ff00ff00ff00ff00ff00ff00fffff0000aaaa0000ffff000000000000ffffffffccccccccffffffffccccccccf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 8 => 0xff00ff00cc00cc00ff00ff00cc00cc00aaaa0000aaaa0000aaaa0000aaaa000000000000ffffffff0000ffffffffffffa0a00000a0a00000a0a00000a0a00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffff0000fafa0000ffff0000fafa0000ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
  | 0, 9 => 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0ffaaff00ffaaff00ffaaff00ffaaff00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffff00000000f0f0f0f000000000fffa0000ffaa0000fffa0000ffaa0000fff0fff0ff00ff00fff0fff0ff00ff00ffffffffccccccccffffccccccccccccffaaffaaffaaffaaff00ff00ff00ff00
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000aaaaffffaaaaffff0000ffff0000ffffffffffffaaaaaaaaffffaaaaaaaaaaaaffaa0000ffaa0000ff000000ff000000aaa00000a0a00000aaa00000a0a00000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000ffff00000000000000000000
  | 0, 11 => 0xff00ff00fc00cc00ff00ff00fc00cc00ffffaaaaaaaaaaaaffff000000000000fff00000fff00000fff00000fff00000fff00000ffa00000fff00000ffa00000fffa0000fffa0000fffa0000fffa0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffffffff000f000fffffffff000f000fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 12 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffff0ff00f0f00000fff0ff00f0f00000ffff0000ffaa0000ffff0000ff000000ffff0000a0a00000ffff0000a0a00000ff00ff00ff00ff0000ff00ff00ff00ffffaaffaaffaaffaaffaaaaaaffaaaaaaffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000
  | 0, 13 => 0xff0000ffff0000ffff0000ffff0000fffffff0f0aaaaa0a0fffff0f0aaaaa0a0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffffff0000000000000000ffffffffffffffff00000000fffff0f0000000000000ffff0055ffff0000ffff0055fffff0f0f000f0f0f000f0f0f000f0f0f0000055ffff0055ffff0055ffff0055ffff
  | 0, 14 => 0xf0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffaaaaaaffaaaaaaff000000ff000000ffffffffccccccccffff0000cccc0000ffaa0000aaaa0000ffaa0000aaaa0000ff00ff00ff00ff00ff00f000ff00f000ffffffffffaa0000ffffffffffaa0000
  | 0, 15 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fff0fff0f0f0f0f0fff0fff0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000ffff0000
  | 1, 0 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff00aa00aa00aa00aa00aa00aa00aa00aa0000000000000000ffff0000ffff0000afafafafafafafafafafafafafafafafccffccffccffccffccffccffccffccffaaaaffffaaaaffffaaaaffffaaaaffffafaf0000afaf0000afaf0000afaf0000
  | 1, 1 => 0xffffffffffaaffaaffffffffffaaffaaaaaaaaaaaaaa0000aaaaaaaaaaaa000000000000333333330000000033333333aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffff0000ffffffffffff0000ccccccccccccccccffffffffffffffffaaaaaaaaafafafafaaaaaaaaafafafafffffccccccccccccffffcccccccccccc
  | 1, 2 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fc00cc00fc00cc00fc00cc00fc00cc00ffffffffffff0000ffff0000ffff00000055005500550055005500550055005555505550555055505550555055505550ffaaffaaffaaffaa0000000000000000ccccccccccccccccccccccccffffffff00000000555555550000000055555555
  | 1, 3 => 0xfffffffffcfcfcfc0000000000000000ffffff00ffffff00ffffff00ffffff00ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaafaaafaaafaaafaaafaaafaaafaaafaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 1, 4 => 0xffffffffff00ff00ff00ff00ff00ff00ffffccccfcfcccccffffccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaa0f0f00000f0f00000f0f00000f0f000055550000555500005555000055550000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f00000000000000000aaaaaaaa00000000aaaaaaaa
  | 1, 5 => 0xafafaaaaafafaaaaafafaaaaafafaaaaccddccddccddccddccddccddccddccdd0000f0f00000f0f00000f0f00000f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffaaffaaaaaaaaaaff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f000f000f000f000f000f000f000f000
  | 1, 6 => 0xffff0000ffff0000fff00000fff0000050505050505050505050505050505050fcfcccccfcfccccc0000000000000000ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 7 => 0xff00ff00ff00ffaaaa0000a0a00000aaaa0000a0a00000aaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555505050505555555550505050a0a0a0a0a0a0a0a00000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaa00000aaa00000aaa00000aaa000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 8 => 0x5f5f5f5f000000005f5f5f5faaaaaaaaaaaaaaaa0000aaaa0000aaaa55555555555555555500550055005500ffffffffffffcccc0000000000000000fff0ff00fff0ff00fff0ff00fff0ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaccccccccccccccccffffccccffffccccffffffffffaaffaaffaaffaaffaaffaa
  | 1, 9 => 0xffffffff00000000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0fffafffaffaaffaafffafffaffaaffaa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaccccccccccccccccfcfcfcfcfcfcfcfc
  | 1, 10 => 0xccccccccccffccffccccccccccffccffffffffff00aa00aaffffffff00aa00aaffff0000fff00000ffff0000fff0000055555555555555550000000000000000ffffffff50505050ffffffff50505050aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 11 => 0xff00ff00ff00ff00ff00ff00000000000000000000ffff0000ffffffaaff00aaaa0000ffaaff00aaaa0000ccffccffccffccffcccccccccccccccc000000000000ffff0000ffff0000fffffff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 12 => 0xff00ff00ff55ff55ff00ff00ff55ff55fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000555555005555550055555500555555fffffffff0f00000fffffffff0f00000ffffffffa0a0a0a0ffffffffa0a0a0a0ffff0000ffff0000ffff0000f0f00000ff00ff00aa00aa00ff00ff00aa00aa00
  | 1, 13 => 0xffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafafffffffffffffffff0000ffff0000ffffffffff00aaaaaa00ffffff00aaaaaa00
  | 1, 14 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff0000ffff0000ffff0000ffffffffffaaffffffaaffffffaaffffffaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a000ff00ff00aa00aa00ff00ff00aa00aaffffaaaaffffaaaaffffaaaaffffaaaaff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 15 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00fffffffff0f00000f0f00000f0f00000fffffffffffffffff0f00000f0f00000ffaaffaaffaa0000ffaaffaaffaa0000afafafafaaaaaaaaafafafafaaaaaaaa
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff50ff50ff50ff50ff50ff50ff50ff50000000000000000000000000fffffffff0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0
  | 2, 1 => 0xffffffffffaaffaaffffffffaaaaaaaa0000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f000003333333333330000333333333333ffaaffaaeeaaeeaaffaaffaaeeaaeeaa55555555555500005555555555550000ccccccccccccccccffffffffccccccccccfcccfcccfcccfcccfcccfcccfcccfc
  | 2, 2 => 0xffffffffffaaff00ffffffffffaaff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffaaaaffffffffffffaaaaffffffffffaaffaaffaaffffffaaffaaffaaffffffffffffffffffff000000000000ffff0000ffff0000ff000000ff000000ffffffffaaaaaaaaff00ff00aa00aa00ffff0000ff000000ffff0000ff000000
  | 2, 3 => 0xffaaffaa00000000ffaaffaaccffccccccffccccccffccccccffccccfff0fff0ffa0ffa0fff0fff0ffa0ffa0aaffaaffaaaaaaaaaaffaaffaaaaaaaaffaaffaa00000000ffaaffaa00000000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0fff0f0f0fff0f0f0fff0f0f0ff005500ff005500ff005500ff005500ff
  | 2, 4 => 0x5500550055005500ff00ff00ff00fffcfcfcfcccccccccfcfcfcfcccccccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000f0f0f0f000000000f0f0f0fffffffffffffffffff000000ff000000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 2, 5 => 0xfffffffff0a0f0a0fffffffff0a0f0a0fafafafaaaaaaaaafafafafaaaaaaaaaff00ff00fc00fc00ff00ff00fc00fc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000ffffffffffaaaaaaffffffffffaaaaaaffaaffaacc88cc88ffaaffaacc88cc88ff00f000ff00f000ff00f000ff00f000
  | 2, 6 => 0xffffaaaaffaaaaaaffffaaaaffaaaaaa000f000f0f0f0f0f000f000f0f0f0f0faaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055ffffffffffffffffffffffffcccccccca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0000f000f00ff00ff000f000f00ff00ff00000000aaaaaaaa0000000000000000
  | 2, 7 => 0xff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fccffccffccccccccccffccffccccccccffffffffeeeeeeee0000000000000000
  | 2, 8 => 0xffffff00cccccc00ffffff00cccccc005555555555555555505050505050505000000000555500000000000055550000ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ccccccccccccccccffccffccffccffccafaaafaaafaaafaaafaaafaaafaaafaaffffffffffaaffaaffffffff00000000ffff0000ffff0000ffff000000000000
  | 2, 9 => 0xfffffffffcfcccccfffffffffcfcccccff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ff00ffffff00ffff03033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffffffffffffffaaffaaffaaffaaffffffff55550000ffffffff55550000
  | 2, 10 => 0xf000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffffafafafafffffffffafafafaffff0000f0f00000f0f00000f0f00000ffffffffffaaffaaff00ff00ff00ff00afafafafafafafaf0000000000000000fffffffffaaafaaafffffffffaaafaaafff0fff0aaa0aaa0fff0fff0aaa0aaa0
  | 2, 11 => 0xffffffffffa0ffa0ffffffffffa0ffa0fffff0f000000000fffff0f000000000000000005555555500000000ffffffff000000005555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ffaaffaaffaaffaaffaaffaa00000000ffffffffccccccccf0f0f0f0c0c0c0c0
  | 2, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000ff00ff00ff00ff00ff000000ff0000ccffccffccffccff000000000000000000000000aaaa000000000000aaaa0000ffffff00ffffff00ffff0000ffff00005555555555555555555555550000000000550055555555550055005555555555ff55ff00ff55ff00ff55ff00ff55ff00
  | 2, 13 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccffff0000fcfc0000ffff0000fcfc0000ffffffff55555555ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 14 => 0xfffafffafffafffafffafffafffafffaffffffffffffaaaaffffffffffffaaaa0000ffff0f0fffff0000ffff0f0fffff03030303333333330303030333333333f0f0f0f0f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff
  | 2, 15 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffffffffffffffff0f0fffff0f00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a005f005f005f005f005f005f005f005fcccfcccfcccfcccfcccfcccfcccfcccfaaaa0000aaaa00000000000000000000aaaaffffaaaaffff0000000000000000ffffffffff00ff00ffffffff00000000
  | 3, 0 => 0xffff0000ffff0000000000000000000000000000ffff000000000000ffffffeeffeeccccccccffeeffeecccccccc5555555555555555555500005555000055555500555555005555550055555500ffffffffccccccccff00ff00cc00cc00ffffffff00550055ffffffff00550055ffffffffffaaffaaffffffffff00ff00
  | 3, 1 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000ffffffffff000000ffffffffff000000ffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafafafafafafafafafaccccffffccccccccccccffffcccccccc
  | 3, 2 => 0xffffffffffffffffffffffffff00ff00fffffffffffffffffafafafafafafafaffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff00000000000000000000f0f0f0f0f0f0f0f0
  | 3, 3 => 0xff000000ff000000ff000000ff000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff0000ff00ff0000000000ff00ff00000000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0
  | 3, 4 => 0xfffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff000000000000000000005555000055550000555500005555fffffafafffffafafffffafafffffafa0000000000000000ff00ff00ff00ff000f0f0f0f0f0f0f0f0000000000000000
  | 3, 5 => 0xf000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 6 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4018030300400c000800c040100065800050500c041a0cb00030050500c12016000142e160183800c000a8500602008018000a09818020e0030000a0a018081c1260001406010704400c000800c1e0207001800050680c04010030000a0c01004100060001406020082c00c0002828120104001800050380c0c010030000a040180802006
  | 6, 0, 1 => 0x140606008ac52c000800c020e0e801800051500c04010030000a0a018043e2960001406060083850c000288806270080180026010041c250030000a2411818020060001444210303800c000288006010f801800050b00c021e0030000a0d018043a0060004006020083800c0002870060600801800050d80c040100300030050600c04016
  | 6, 0, 2 => 0xe40a0d0180800c00028981e0207001800200181802250030000a0d018e002006000146e030100400c00028280c080d06580005010041c360030000a351180802006000400602008d000c00028cc0606008018000a018c8020e003000621001808020060001440031800400c000c014142f170198002d0a00c040100300030051600c04016
  | 6, 0, 3 => 0x1418032100400c0002904062700801800050680802080030000a4001808020060004006020087800c000280c120115801800050500c7e060030000a2601004001960002806060089452c0002834063e008018003d0282806060d300030050b00c020e6000140602008f000c2d0280c460200801c0005050ec020e0030000a3a0180802006
  | 6, 0, 4 => 0x285090030100400e000500c120112801800490800c040e0030000a0a018fc040060001414482381800c000c0141a030100580010010041c080030000a16018048c006000405e030100400c000800c7c010700180003010041c4500300020030100488006000e420030103800c00028800606008a58000513008020e0030000a160180486006
  | 6, 0, 5 => 0x1406540100400c000c040060200839800050b00c02530030000a03290041c0060014406060083800c00188144c0200801800050512006060d30000a200181802006000404c0600838a0c0002858060127801800052708c04010030000a0d019340200600088064c0083800c000292c9406008018000c0180802250030000a26008383a006
  | 6, 0, 6 => 0x14ba032d00400c0002828061f0d065800051000c04010030000a26010043c0060001418030780800c000297006060080187a050188c04010038002003010048600600014b6032d00400c002c8e4145807001800050600cae010030000a0a01824022960001406020095800c002a840060200801800051300802340030000a200182402006
  | 6, 0, 7 => 0x14ca030300400c00029900602008018000505018020e31b000c20a3001802296000145e260100400c000292c060600801800050600c04010030000a621300802006000144c020091000c001c8144c020700180061101800c010030000a0a2f8081c0060001414030100452c000280c0c2b0d065800100180802460030000a5e0180802006
  | 6, 0, 8 => 0x1440060082000c0030828c009008018003902828060614b0000a0303004d40060001418033480400c00028b006020080187a050500c8e060039840a0a0181834197000140602009a000c000c0144c0200839800390288006060030000a0a018041c6760018414660083800c050a00ca80600801c00050600c021d00300014030309434196
  | 6, 0, 9 => 0x14e2020083800c000c014400303005800700a00c0c010030000a26010048c006000142c030083800c0008098040107001800050b00c02000cb0147403118180200700014de060083800c00029b80602008018000505018020814b0000a6d0180802006000144c020090c00c000500c0c01071b18006b01808020e0030001a03010044a006
  | 6, 0, 10 => 0x2834060f010018003902830060200300072050500c120060001418031c00400c000280ce80200801800053980c040e0030000a720180802006
  | 7, 0, 0 => 0x14147e018183c00700014147d008383e7c7000141406009ec10007000e40a030707c5600700014142a0181802007000600a0a3d00c020e7000600a0a01818f20170018414600300486007000c40a780181802507000c40606008ac4a0070001406770091856007000141406009101000700014060f0303856007000e41403031184a007000e47a050500c0c00700014142f019d802757
  | 7, 0, 1 => 0x14060600a1c56007002181403030041c007000600a0a0300410857000280c82070204a007000600a0a0181802817000150803010041c0070001414480180802007000600a0a1600c0c0170001414760083810757000600a0a018041c1d700014060600a0c56007000141403012081c0070001414033b8050200700014140300a003e007000600a03030048c2b70001414033f8383e007
  | 7, 0, 2 => 0x28060600a384a0070001414350180802007000141403032340019700028060600a304a007000145e030087c560070022c0a0d01818020070022830050500c1c1f7000144c06010041c007000141403238188c007000282003010041c007000141403030051200700015100a01818001970001414033b8043c00700014fa0600838567c7000c40a0a0181904007000e40a0a018083c007
  | 7, 0, 3 => 0x14020e0f820560070006072050500c0c1970001414034b8041c0070001414034b0081c007000144403010041c007000152a03010041c007000e40a0a0181928007000280c01230204a007000f40a0a030041000700014140303005260070001414030087c00927000141403032441c00700014060600958560070001414030087d200070023c72050500c0c0070022c2803030051c007
  | 7, 0, 4 => 0x164720a018181c00700014147d0181802927000140606008ac00927000c40a2201818020070006014030300486257000600a5d01818020e7000140606008ad20007000000a0d0180802006000e40a0a018e01c00700014147a018048600700014f026010041c007002283005018181c2b7000600a990500c0c0170001406980083856007000600a0a019a4020e70006062050500c04017
  | 7, 0, 5 => 0x28060600a144a0070002806010f07c4a0070023c0a0a0300410007002280a0a018081c00700014060600a6c560070001414580196802007000e40a0a01808880070002820030300468007000140657008385600700014069a0300456007000e40a0a019dc1c007001841460030048c0070001414020087810007001e00602008384a0070001414033b16802007000541403030044a007
  | 7, 0, 6 => 0x22862050500c0c007000141437018180200700014142f01818001a7000e40a0a1780c04007000e40a0a018181c9f7000280606138044a007000600a0a0300410197000153c23008383e007001640a0a2c0041c00700028060600894009d7000293803030044a0070001414060082128007000e40a0a018f81c007000142803008383a0070000c0c01408ac4a00700014142f018e002007
  | 7, 0, 7 => 0x14ba030300486007000600a0a5280c0c01700014140607020001a70001414030300478007000e40a0a010381000700014140300a0d4800700014143a0181802007000e40a0a0680c0c007000c40a0a019340200700014140301005460070000c0c010f0ac4a0070028806a100838560070002806010f8954000700014143800838100070000c4602008384a00700014142f019dc02007
  | 7, 0, 8 => 0x155803010041c007000e414030707c4a0070000c0c01158954000700014147a018048c007000141403558180200700014140600aa81000700014060600aa456007000600a0a2c2a0020e700028060f030384a0070001414a7010041c007000141402009101000700014060f0103856007000154c0a018181c00700014142f018f8020070001414770083810007000148203030041c007
  | 7, 0, 9 => 0x2cc142f0181802b27000141403012c41c00700014142f0100410007002c030050500c021f700014140300abc3e007000600a03008383e2b700014142f018195c00700014140300a900019700014143e0083810007000140677008395a00700028060600a0c4a007000141403032083c00700014140c018043e007000e462050501810007000601403030048c257000607a050500c0c017
  | 7, 0, 10 => 0x141403238383e0070022c280303004001970001414030103800b57000600a0a01808021e70001418030300456007000140602008ac00197000285e030087c4a007000e40a0a5a0181c00700014140d030041000700014800a0181802007000e40a78018181c507000282003030043c00700028fa06008384a7c7000e40606070ac4a007000002003010041c0060001414260300400197
  | 7, 0, 11 => 0x14060600af45600700228300a018181c257000600a0a01818029470001414030300578007000140606008ac00bb700028020e0f8204a00700014060600ae85600700014ba030300572007000611e050500c0c017000144403030043c00700014140300839700070001414030083948007000156e03030041c007002c0300501818022b7000e40a0a018196c007002cc14060083810b27
  | 7, 0, 12 => 0x600a0a018e0020e7000141406008397e7c700014147a018049e0070001406020083856007000144403030057c0070002806060089400927000141403010391a00700014ba03030048c0070001414262b8041c00700028060600895200070001406470303856007000600a0a3f00c0c0e7000e40a0a2400c0c00700014f02f018180250700015100a018081c007000bc0606008ac4a007
  | 7, 0, 13 => 0x600a0a019dc020e7000158623030041c007000c40a0a018191a007001840a0a24018020070006072050500c040e7001841460008383e00700014f006008381050700018020e040ac4a007000280657008384a00700028069a030044a0070001414030100584007002c00a0a01808020070001414064102000197000600ac10500c0c0e70001406012187c560070001414c05381802007
  | 7, 0, 14 => 0x2880a0a0189c02007000600a0a01b200c0e700014440303004f6007000141403030058e00700028202f018180200700184c0060083856007000140606008ad8c007000600a0a018f8020e70006072310282806067000e40a22018181c007000141403030058a00700014140600ad810007000600a0a018080244700014f003078081c007000141403032b928007000e40a0a018181cc47
  | 7, 0, 15 => 0x14442f01818020070002820060083810007000152a2f01818020070001414030083998007002784606008384a007000140623078081c007000e40a0a0307810007001c00a0a018180200700014147e01818860070001414cb0181802007000142803010043c007000140606008d056007000600a0a1780c04017000141403033281c00700014144803004100070001414030100592007
  | 7, 1, 0 => 0x14140300839a0007000144406008381000700014144e0180802007000152a060083810007000c40a410181802007000e40a0a0180886007000144003030041c007000280606008399e007000600a0a010041c08700028060600aa44a00700014140303338020070001414cd250180200700014f00c018180200700028060f010384a00700014f0030100400197000600a0a0680c0c017
  | 7, 1, 1 => 0x1414030100400d470000cee01070ac4a0070001406230100400197000e40a0a0181946007028282848018180200800014f003010041c0070001414010f8210a00700014140300a043e0070034c0a0a0181802007000606205050180208700014140303005a400700014140300abd48007000601403008383e2570001406012307c5600700015a203030041c0070001414033b80486007
  | 7, 1, 2 => 0x14060600839b600700028060600ae84a0070001414da018181c00700364060600839b0007002c0300a018180225700014060107074560070001414030335c1c007003580a0a0300410007000600606008385625700015aa03030041c0070001428030100488007000281803030044a0070002806020089400197002280a0a1780c0c00700014f4030083856007000e40a0a01a0c3e007
  | 7, 1, 3 => 0x14147e018188c00700014140600839be00700015100a018183c00700028060600af44a0070001414020090c10007000e40a0a0187c0019700014144e118180200700014060200839bc0070001414dd01818020070002806060089400bb7000141426010041c007000600a0a0181802b67002280a0a03038100070001414066e03810007000140c010421456007000141466018041c007
  | 7, 1, 4 => 0x2806012187c4a00700014ba03008383e0070038c2803030041c007000e40a0a01818b40070022c2803010041c007000600a0a01819040e7003880a0a0180802007000e40a0a1781810007000141403030791a007002cc0a0a018181c1a700015c203030041c0070023c0a0a700180200700014282f0180802007000280647030384a007000c40a0a018054800700015320a018043e007
  | 7, 1, 5 => 0x1414033b8048c00700014066900838560070001406e60083856007000c40a030100456007000158623010041c0070006072050500c0c1e7000e40a03030ac00197000e40a0a018088c0070001414014187c10007000142802008381000700014140600a8c1000700014142f53818020070001414e50180802007000600a0a2400c0c017000c40a0a130180200700014140303005c8007
  | 7, 1, 6 => 0x3bc0aee018181c007000141426030046800700015da03008383e00700014142f0181962007000141803030080200700014140300bb03e007003ac0602008384a0070000c0c01218ac4a00700014140303005d400700014060200839d2007000140606008ad400070001414032a0180200700015d00a018180200700060141001818020e70001414e701818020070001532030300456007
  | 7, 1, 7 => 0xc40a0a0320810007001840a2001818020070001406060091056007002c072050500c0c0070001414062d00410007000141403030050000700014140600bd0100070001414065883810007000280606008d04a00700014140303005e600700015e40d01818020070001414f10181802007000600af00500c0c0170001414010f82000197000600a2201818020e70001414024103810007
  | 7, 1, 8 => 0xe40a0a018183419700014142f018191a0070002806012307c4a007000f40a0a018043e00700015100a1780c0c007000140676008385675700015ea0c018180200700014f003008383a007000153c0c0181802007000600a0a030043c087000140c01040ac001970001414020091810007000140606009ec560070001414a5018043e00700014140303004ac0070001414030320886007
  | 7, 1, 9 => 0x144403030048600700014140300be03e007000141406070211a00700014b0a80083856007000607205050bc06067001840a0a018180229700015100a0303810007000e40a0a0181992007000540a0a0180802007000c40a200181802007000154a03030045600700014140600bdc10007000600a0a018080243700014060600839ec00700014140303005200070002820030300486007
  | 7, 1, 10 => 0x153c230300400197000c40a7801808020070280c46fa010041c0080001414030087948007000280601070744a0070001414f90181802007000600a0a01805061f7000600a1401808020e700014140600b0810007000600a0a0181802a371e81414031181802008000140623008383a007002c00a0a03004100070000c0c01230ac4a007000f40a030300456007001e02003030041c507
  | 7, 1, 11 => 0x1414200181802007000e40a0a2700c0c00700015fe03030041c007000c40a0a0181802297000141403033f81c0070023c0a0a018043e007000141426030043c00700015fa0600839f800700014140301004009d700014149c0180802007000280c01042144a00700028060600a044a007000000a26010041c006000607205050181c08700014060200a04560070001414037d8041c007
  | 7, 1, 12 => 0x14f0030100468007000600a8401808020e700014067700a1c5600700014140303006080070001414030340c1c00700014147e018383e0070038c2803010041c0070022c2803030043c0070001415020181802007000600a0a018043e197000141403032088c0070001406020087856007000141803010041c0070001414030087d280070002806060083a02b27000e40a0a01c001c007
  | 7, 1, 13 => 0x1414030707c001a700014060600a5056007000282003030048c007000280669008384a00700014145e0181802007000140677008ac00197000c41403010044a0070001414cd0181802007000141403030060c007000e414030309400197000600a0a01818b40170023c0a030300456007000c40a031180802007000e40a0a0181800d470001414030083a0a007000600a0a1781802087
  | 7, 1, 14 => 0xe40a0a0310c10007000e40a0a8580c0c007000144403030048c0070001406380083856007000e40a0a130181c007000c40a0a0183c0c00700014280301004860070001414030300614007001740606008384a00700014fc030303856007000600a030300456197000600a0a01808024670006212050500c0c0e7000e40a0a018394800700014140684038100070001406020083a0e007
  | 7, 1, 15 => 0x43c0a0a0181802007000600a880500c0c0e7000140677008385600700014140323818001970001406060083a1c0070001406060083a1a00700014147d018181c1a7000e5c4050500c0c00700014147d010041c7c7000140606070ac001a7000e40a0301038560070001414030303a1800700014144e0300410007308e40a0a0181800198000e462050500c3e0070001414064107810007
  | 7, 2, 0 => 0xe462050181856007000280c0104094001970001414038881802007000280606009ec4a007000141403030055e0070001414060082000d470001406060082c5600700014060600aa856007000600a0a018181c8d7000162003010041c00700014140c018180200700014142f0180548007000280606009104a007000e40a0a7280c0c0070001406020091056007000600a0a018b80c0e7
  | 7, 2, 1 => 0x141403010052000700016280a01818020070022c282f018180200700014144a1781802007000145e0301004560070022830050500c040e7001840a0a72818020070001414640181802007002cc1403008383eb270001414010729010007000162603010041c007000280676008384a75700014063e008385600700014140d018043e007000c40a0a3e818027c7000140712010041c007
  | 7, 2, 2 => 0x14140303006300070022c28060083810007002cc06060083856b27003880a0a03004100070001404010702056007002283031028280606700028b0a8008384a007001841460030040019700014f003010043c007000141a03030045600700014142f0190802007000c40a0a0087c100070045c0a0a0181802007000162c03010041c0070001414030100400927004540a030300456007
  | 7, 2, 3 => 0x14140600c7010007000000a2001818020060023c151b01818020070001414030310d1a0070001414030300634007000c40a060082056007000c40a0a0195c0200700014f003008383e507000e40a0a0311810007001840a0a01824020070001414038c8041c0070000c020e0f8ac4a00700015100a0181886007000142803010048c0070001414e50300410007000f41403030044a007
  | 7, 2, 4 => 0x600a0a01c880c0170001642060083856007000c40a0a0182402007000141403410383e007000e40a78018081c0070006240050500c0c017000b40a0a0180802007000e42a050500c0c007000280606008963e007000600a0a2700c0c017000280602008784a0070006072050500c0c437000141403034781c007000140623010043c007000153c23030057400700014151d0181802007
  | 7, 2, 5 => 0x141403928041c007000e40a0a018783e007000280602008954000700028060600a504a007000000a0a018180229600014147a018040019700014140600a38100070002806a10083a48007000142c03030041c007000140723010041c00700014060600ad85600700014402f018180200700014f00301004880070023c1403030044a007000141448018043e007000153c23010041c007
  | 7, 2, 6 => 0x14142f01c980c007002880a5d018041c0070001490030300456007000280638008384a007000e40a0a018184e007000600a0a018041ca470001406064103856007000e40a0a01818009d7000c40a0a0183c04007000e40a0a4e00c0c0070001414c0018180200700014f0031f0041c007000c40a9e1181802007000282003008383e007000e40a030320456007000601403030044a197
  | 7, 2, 7 => 0x14142f01818022970001406230100488007000600a0a0300486087000e40a03030785600700028060607094001a7000e41403010384a00700014b603030041c007000144403008383e00700014140303004d0007000600a0a13018020e7000152a03008383e007000141529018181c007000140728010041c007000e40a03118081c007000141403030064e00700014f02f0180802007
  | 7, 2, 8 => 0x600a0a25018020e700061c4050500c0c01700028060600aa84a007000600a03010041c2b7000141403031191a00700014f0020083810007000141526030381000700014140c0180802007000280602009104a007000540a0a0300410007004a80a0a0181802007000400606008385600700014060200839b00070006062050500c021f7000280677008384a00700015100a018188c007
  | 7, 2, 9 => 0x60620501818022b700014152e030041000730814140303038001a80006072050500c0c4670001414010f07c100070022c28031f0041c00700028063e008384a007000c40a033b80456007000e40a0a968181c00700014142c0181802007000600a0a7280c0c01700014060600cb056007001840a23010041c007002c030050500c04017000141403030065600700061161401818020e7
  | 7, 2, 10 => 0x281a03030044a007004cc0a0a018181c1a7000141a031181802007002280a0a018383e00700014060600cc8560070001414060083a62007000141406138041000700014ba030300400197000280606008940130700014140600820009d7000141403238081c007004bc0a0a01818020070023c0a200181802007000285e03010044a007000e40a0a0181906007000140c014082056007
  | 7, 2, 11 => 0x166e0a018180200700014140f030381000700014140300a8c3e007002280a0303038560070001414030083a6c007000141426030048600700014060600cd4560070001414030300668007000e40a0a1780c3e007000c40a0a0191c0c007000140c010f02056007000600a0a032081c087000280401070204a007000e40a0a3e8181c7c700014142f0183c0c0070001414030090d48007
  | 7, 2, 12 => 0x14140600a0c10007000167403030041c007000e40a2f0181856007001841460010041c0070001414069c8381000700014f026030041c50700014146d0181802007000600a0a030048c087000e40a0a018181d387000e40a0a0707c100070022c2803030048600700014ba03030041c0070023c0a0a01818022970001406020090c56007000140677010041c007000c41406008204a007
  | 7, 2, 13 => 0x5040a0a01818020070001406014187c56007000168003010041c0070001446060083a7e007004f80a0a01818029d7001e00606008384a507000141403034f40200700014060600a8c56007000c40aeb0180802007000e40a0a018180092700014060600cf056007000e40a0a0181920007000154c22018181c00700014dc0a018180200700014073b00838560070001414a7008383e007
  | 7, 2, 14 => 0x141403030068c007000141403588383e007000600a7801808020e700014142f0087c10007000600a0a01c980c0e700028060600ad84a007000141403030068a007000602a050500c0c0170001415440181802007000e40a060702056007000153c23030043c007000e40a0a0195c1c00700014140600821e6007000e40a0a01a680c007000600a0aa180c0c0e700014140300d083e007
  | 7, 2, 15 => 0x600a0303005022b7000289003030044a007000600a0a01cb80c0170001414030091948007000600a0a018043c1f70001406010f8ac00197000280606410384a00700014067700a04560070001415490181802927000153c23348041c007002283005050bc06067000141a0303008020070001414064110c10007005200a0a0181802007000168e0a018181c007000154e060083856007
  | 7, 3, 0 => 0xe41403030784a007000000a0c018080200600014ba03030055200700014140600821200070001406062d00456007000600a0a018184e01700014060600bd056007000141426030048c007000600a0aa500c0c0170001406065883856007000145e060082056007000600a0a4e00c0c01700014142f0195c02007002283005050181c087000000a0a0182402006000282026030041c007
  | 7, 3, 1 => 0x53c0a0a018181c0070002a9c03030044a00700014154d030041c007000141457008381000700014147201818020070022c2803030048c00700015100a018383e007000e40a9e118181c007000600a03030043c2b7000601403010041c2570001406020091856007000600a0311808020e70001414030303a98007000141406008200092700014067700878560070001414030352c1c007
  | 7, 3, 2 => 0x141553018180200700288142f01a840200700014f0030100486007000145e0c018080200700060620a01818022570001414030087c01527000600a0a0183c0c0e7005440a0a018180200700014140300b083e007002c00a0a018043e007000141402008210a007000880606008384a00700014142f018240200700014140301005020070001414030707d1a0070001415500181802007
  | 7, 3, 3 => 0x14142f0183c040070001414033b8050e007000141403030063e007000140606070ad1a007000600a0a01818028370001407560083856007005540a0a0189c020070001414033a01802007000141473018181c0070001510030303856007000141403aa0041c007000141403238183c00700014147e0181800197000c40a0a018043a0070006072050500c1c1f700014060600bdc56007
  | 7, 3, 4 => 0x141559018180200700014140300b243e007000141403035601c0070001414033b8040019700015320a0180802007000607205018181c2b7000e40a0a0600c0c007000e40a0a01808001970023c0a0a01818020070001414a80083aae00700014060600b0856007000e40a033b83856007000280c010f0204a007002c00a0303004560070028814a100838100070001414064111810007
  | 7, 3, 5 => 0x280c010409540007000400606010041c0070002806020090c4a00700014ba03010041c00700014f416018041c00700014140303006ba00700014140600aa41000700014140303006b800700014140303006b6007000600a0a1780c021f700014140f01038100070001406230100486007002c030390282806067002281403030384a007000141403030052800700014140303006b4007
  | 7, 3, 6 => 0x14156001818020070001414040181802007000600a2f01818022b700028060600a8c4a0070023c0a0a01824020070057c0a0a0181802007000c40a5d018180200700014060600b2456007000600a0a008383e087000145e033b80456007001841460030043c007000e4142f018184a00700015820a018181c00700016bc03010041c007000c40a0a019a402007000141a03010041c007
  | 7, 3, 7 => 0x14140c0300410007001840a0a238181c007000141402008200019700014f003010048c007000141403030041600700014ee01070205600700016c603010041c00700014140303006c4007000e41406070204a007001e02003010041c00700014144e018043e00700014140303006c2007000600a0a01818029070002806014187c4a0070001414033b8041c007000e40a0a0190c3e007
  | 7, 3, 8 => 0x1414a50180802007004540a0a01818020070001414060083acc007000149c03030045600700014140600ae81000700014140607020016570002806010f89400197000e40aeb018081c007000e40a030310c560070001414030087c00d47002c030050501802087002cc0a0a01818029d7000600a0600838102b7000600a0a0195c020e700028060600896c8007000600a0a01a680c017
  | 7, 3, 9 => 0xf40a0a01808020070001414012187c10007000140606008ac00d4700014147a018043c007000141426008383e007000140623010048c0070001414030103a98007005a00a0a01d9c1c00700014140d01818020070002806062d0044a007000141403032b81c00700028060600bd04a007000c40a0a019d802757000285e06008204a00700014140600af410007000141416018041c007
  | 7, 3, 10 => 0xe40aee018081c007000600a9e11818020e70001414030083ad87570022c2803008383e007005ac0a0a238181c007000c40a0a2c2a002007000e40b6a018181c0070001406010729056007003880a0a018043e00700015d62f01808020070053c0a0a018081c007005a40a0a0181802007000601403030043c25700061440a01a84020e70000c0c011589400197000280602009184a007
  | 7, 3, 11 => 0x1494060083856007003880a03030045600700014140303006de007000141403032080019700014140303006dc007000141403b68041c0070005414140181802007000c40a030087c5600700015d6020083810007000140c012182056007000601403030044aa07000e40a0a019183e00700028060600bdc4a007000144c060083856007000600a0a0183c040e70001414e5018043e007
  | 7, 3, 12 => 0x14147e018081c007000600a0a0600c0c017000600a0a0180802197000e40a0a018383a007000600a033b8041c2b70001414030100528007000282003030040019700060720a018181c257000e40a0303118560070001414820707c1000700014f0032b8041c507000141406008d0100070023c0a0a018080200700015ca030300456007002c01403030044a0070001414068f03810007
  | 7, 3, 13 => 0x1414012307c10007000140c82070205600700014141b0181802007000153c230300486007000152a03b98041c007000144403030040019700014b62f018180200700014060600839bc50700014140303006e400700014142f9480c0c0070001406060083ae2007000e40a0a030210a00700014ba03030043c00700028c0060083ae0007000e40a0a0181902007000162003030048c007
  | 7, 3, 14 => 0x1415770196802007005d80a0d0181802007000600a0a01804861f70002820032b8041c00700014060600a385600700014142f018043a007000600a0a0191c0c0e7000c40a0a018e0020070001406060083aea007000c40a0d018080200700015960303004560070023cc20a300180200700060142f018180225700014140301038001a700028060600b244a0070001414030303ae8007
  | 7, 3, 15 => 0x14480a018180200700028060600894017a7000140606008ac01797000140626010041c007000e6f00a018181c0070001414010707410007000144403030041c007000c40a0a019dc020070006014060083810257000540a0a018043e007000142803078081c007000140c012302056007000e40a0a019a41c007000c40a0a01818001a7000142003010041c007000e462050500c04007
  | 7, 4, 0 => 0x540a0303004560070001414030083afa00700014140d01808020070001406014087c56007000600aeb01808020e7000600a0303004862b7000c40a0a018f80200700014140303006f8007000141403035ec1c007000000a16018041c006000289c03030044a0070001406770090c5600700014140600a041000700015e00a0181802007000e414030310c4a007000e40a5d018181c007
  | 7, 4, 1 => 0x14060200839f800700014280c01818020070001428030100400197006040a0a0181802007006000a0a01818020070002806060089400d47001840a5d030041c007002cc1403010041cb2700060c20a30018020e700014142f019a4020070001414030087c009d700014142f01b980200700014149c018043e007000140726030385600700014157f018180200700016fc03010041c007
  | 7, 4, 2 => 0xe40a0a019d81c757000141403c10181c0070001444033b0041c00700015320a03004100070001414690083810007002884403508041c0070001414e60083810007000153c23030048c007000c40a0a010041000700014072e0300456007000280601072904a0070001414032381886007000e40a0a030200019700014060600a14560070001406010f07c5600700014ba2f0181802007
  | 7, 4, 3 => 0x600a0a018048c1f70000c0401070ac4a007000144458018041c0070005006060083b0c0070001415851780c0c007000c414030087c4a0070001414030300708007000280c01218204a00700014ba0600838100070001414030300706007000140606138045600700014b05d540041c007000284c06008384a007000140606008ac009d700015380303004560070001414060082140007
  | 7, 4, 4 => 0xa0a018183419600015e40c0181802007000140606c40385600700029ca03030044a007000e40a0a2c2a01c00700014f003010041c50700014060600839d3877003881403030044a007
  | 8, 0, 0 => 0x500c0c01070204a008000141403010048c0070001414030316802007000141403032c41c007028280676030040019800014142f03004100070001414030087c00197458141403030048c008308280606008384a008028293803030041c008029e0140303004001980280c0c0140838560080001414a7030041c0071881414030300400508028282803030043c008028280c010707c10008
  | 8, 0, 1 => 0x2828fa03030043c00802828282f0181802008000141403030391a00702828060600839bc00800015100a018181c007510141403010041c008028285e030316802008028298603010041c008029e014032b8041c0080280c0c01070adb00080282806230300400198188280606008384a0080280f12060083856008000600a0a01818021e7000140606008ac0019702828b0030300400198
  | 8, 0, 2 => 0x280c0c01070ac0075818814140303004560080282828060083810008028280602008384a0080c0141403030041c1f80006072050500c0c0e70282806060083a48008510c40a0a01818020081c815e40a018181c0080c2cc0a0a01818020e8458282803030041c00800014140303005840075981414030300554008002c00a0a01818020070282806020083856008028285e03008383e008
  | 8, 0, 3 => 0xc58141403030041c008000600a0a030041c08702828b0030300552008b40e40a0a018181c00802bc8140600838100081c814147d018181c0080282806060083aae008000600a0a1780c0c017000141403030059200702bc8142f01818020081c8141403036281c008758280606008384a0080280cee060083856008028280606008392000802828060600839d2008028bc06060083856008
  | 8, 0, 4 => 0x1414030300400d471c814140303038005081881414030309c0200802e341403030041c008028280c01c5038100080c017180a01818020e818814140303004009d8028285e7d0181802008458141403008383e00800014144e0181802007028280660010041c008000e40a0a018188600702a781403030040019830814147d030041c008028285e0303007140085981414030300486008
  | 8, 0, 5 => 0x141426030041c00702828060600a0456008028280676010041c00818814f00a01818020080c014141401818020e81c814140303038001a802bd41403030041c008000141403008394800702e3c1403030041c008c70141403030041c008458140606008385600802bf4060600838560080500f1206008384a008000280606008940019702828fa060083810008029e01403010041c008
  | 8, 0, 6 => 0x1414e501818020070282806060087856008028281803030041c0081881414033b018020080022c2803030041c00700014144a030041c007028280623010041c008003880a0a0181802007000140602008385600702828b003010041c00802bc814031c0041c0083081414030300400198000c40a0a018043e007510141403030043c0080001414060090c10007028285e030300400508
  | 8, 0, 7 => 0x282806060083a0e008050bc0606008384a0080282806060083ad80080500c0c0107094007580c014140303640020e8028280606008200019818814140311818020080c015e40a01818020e8028280606008784a008000c40a0303004560071881414580181802008029e014030300468008000e40a0a018188c0070c014148401818020e8598141403030048c008028280c010702000508
  | 8, 0, 8 => 0x14140600918100070282a2003030041c0080c014147d01818020e80c014060600838560081c8141403030385600851014140303004f6008188141403030052000802e481403030041c0080282828030300486008510e40a0a018181c00800014140641038100070500c0c01070972200802828f403030041c0080282aee2f01818020080c0141403008383e0080282806020083800b28
  | 8, 0, 9 => 0x282806e6030041c008998e40a0a018181c008188141403030080200802a7814030300574008028285e030300456008000600a0a01818024370282a2603030041c008028280660030043c008028280606ca8041c008028280712030041c0080282806060083a0200851014142f0181802008028285f1b0181802008ca0141403030041c00845814f003030041c0080282b2603030041c008
  | 8, 0, 10 => 0x14060600a04560070001414039701802007000141403008783e00702a781403010041c008458280606008384a008028280c010702056008029e01403030043c008028285e03030044a0080282806060083b0c0080282a2c03030041c008028280796030041c00800014f003010041c007000141403930181c00702bac140303004001985101414060083810008000540a0a0181802007
  | 8, 0, 11 => 0xcc0141403030041c008028280623030043c008000140606008785600702828b003030043c008000280602008384a007cb8141403030041c008000140623010041c007188153c0a01818020080280c0c01070ad5a0080001414030309c0200702828fa030300486008028280676030043c00800014140303004009d700014149c0181802007028280c01070204a008028282803030048c008
  | 8, 0, 12 => 0x2960ba03030041c008458141403030051c008028280723030041c008308141403010041c008000600a0a0181802467000e40a0a018383e00718814140303004007c802828060600a041c00802a781423030041c008000c41403030044a007000141403078181c007598141403008383e0081c814f00a018181c008028280799030041c008188141403032a00200802828060200838007c8
  | 8, 0, 13 => 0x282806770083856008188141403010041c00800014142f018043e00702828060200838100080c2880a0a01818020e80280c0c010707c560081c8141403118181c00800014147d030041c7c7000e40a0303038560071c8141458018181c008029e0142f0181802008308c40a0a01818020085981406060083856008cd0e40a0a018181c0081c81414033b0181c0080001414030300506007
  | 8, 0, 14 => 0x2828b02f01818020080c0141403030041c2580022830050500c0c0e70001414010707c100071881414030300410008308141423030041c008308141458030041c0080282b3803030041c008bb0141403030041c0080c0141403030041c2b8028285e033b01802008029e01406008381000802828fa03030048c0080c0280606008384a008028280c01070233600802a641403030041c008
  | 8, 0, 15 => 0x28285e030300400b280282806060083b3e008510141403030048600802a781403030043c0080282806060083a7e0080500c0c0107094019e8000140c0107020560070001414032b8041c00702828b00600838100080001414034d0180200702e741403030041c0081c81414030359c1c008000141403030040092702828ec0600838100080001414030300520007000145e030300456007
  | 8, 1, 0 => 0xc014140330018020e8000280606008784a007bc0141403030041c008002881403508041c007028280c010702000b280282806060083b22008028294a03030041c00802bac1403010041c0080282806060090c5600802a781403348041c008028280677030041c008028282803008383e0081c8141403030081c008028285e0303004009280280c0c01070adf80080282806010707c01a08
  | 8, 1, 1 => 0x282a9203030041c00802bc81403008383e0084581414030300400198308141403030043c0080c014f00a01818020e80282806010707d480081c8141403030391a00800028060600895400071c8153c0a018181c008028285e030300802008000141403078081c0070282a8003030041c0080285006060083856008000153c23030041c00718815d60a01818020080282806060090c4a008
  | 8, 1, 2 => 0x1414030100400197028280606008781000802a78142f018180200802bc806060083856008478141403030041c0081c814140303038007c8510141403030048c00800014067700838560070500c0c010707c4a008000e41403030384a0070c01414033b018020e8598280606008384a008aa8141403030041c0081c8141403032a01c008028280c020083810008000600a0a018041c1f7
  | 8, 1, 3 => 0x308e40a0a018181c00802a78140600838100080282806067d0041c00802828fa03008383e0080282806060091856008002c030050500c0c017510144403030041c00802828066003004860080c014140311818020e8028280606008392800802829fa03030041c008000600a03030041c2b70c014145801818020e8028280601c50383e00802bd4142f018180200800014140c0181802007
  | 8, 1, 4 => 0x28294e03030041c00830814142f01818020081c8c40a0a018181c00802828067603004860081c81414030303810008000280c01070204a007029f4060600838560080001414030090c3e007029e014030300486008bb0c40a0a0181802008028285e0c0181802008000141403238181c0070280c0c01c503856008000285e03030044a007028280606009184a008188141403c481802008
  | 8, 1, 5 => 0x28281a03030041c0080c014140303008020e8001841460030041c00702bac1403030043c00802828ba03030041c0083081414060083810008b58e40a0a018181c008028280623030048600802e881403030041c00800015d603010041c007028285e03010041c0080001406060090c5600702828b00303004860080c0141403d0818020e89f0141403030041c0080282806010707c00508
  | 8, 1, 6 => 0x1c815d60a018181c008479840a0a0181802008000141403009183e0070c0153c0a01818020e8029e01403030048c008028280c010702001a48188141406008381000802d8c1403030041c0083c0282003030041c0082c8141403030041c0080282806060083ae00080282806060083b4600818814142f0181802008028280660030048c0080280c0c01070ac005081881414030300400758
  | 8, 1, 7 => 0x28280ca10083810008718141403030041c008028280623030048c008458141403010041c008510141403008383e008000601403030041c257000140606009185600702828b003030048c008aa8c40a0a018180200800014147a018041c007790280606008384a0080c0141403032a0020e81881414037001802008d28141403030041c008028285e030328402008028280676030048c008
  | 8, 1, 8 => 0x282806010707c4a0080c1840a0a01818020e851014060600838560080500c0c01c50384a0081c81414ee018181c008028500606010041c008458c40a0a01818020080500c0c01070974c0080282806010707c56008000141406008210a00702bac142f0181802008478c40a0a01818020080282806fa010041c0080280c0c01070ac018780001414030300502007000141403008383a007
  | 8, 1, 9 => 0x2806060090c4a00700014ba03030041c0070c0c40a0a01818020e80c0141403030041c0880280c0c01070ac4a00800015320a0181802007000141403348041c007000141403730041c007000c40a0a01808020071c8141403c48181c008000e40a0a018180019702e9c1403030041c0085981414030300400198051f40606008384a00802a781403030048600802bac14060083810008
  | 8, 1, 10 => 0x1c814140303038007580001414033b0041c7570c014140303284020e80282b1206008381000800014140600820001970c0141403010041c00818814140d01818020080282807a8030041c008028280660008383e0083081414030300486008028285e03c481802008028280606008397e0080500c0c0107094005089f0c40a0a01818020086c81406060083856008778e40a0a018181c008
  | 8, 1, 11 => 0x29e006060083856008000280606009184a007000f40a0a018180200702df81403030041c008028280676008383e0080c015d60a01818020e8000141458540041c007028289403030041c0080001414a501818020070282806060090c100080280cc006008385600802ea41403030041c008029e01403008383e0080c0c40a0a01818020081c814142f018181c00802a781403030048c008
  | 8, 1, 12 => 0x296006060083856008000141403010043c007308141403030048c008510280606008384a008028285e060083810008028280c0107020007580280cec060083856008028280c01070233e0080282828030300400198028280623008383e0080001406010707c5600702828b003008383e00802828067603005ee008718141403010041c008458141403030043c008028285e030300400758
  | 8, 1, 13 => 0x280c0c01073a45600800014147e018181c0070c0141403c4818020e8000600a0a018180219702828060600918100080282a922f0181802008d58141403030041c008000141403030052800702bac14030300486008458e40a0a018181c0080500c0c0107097540080023c0a0a0181802007029e01403030041c5080282806010707c00b280500c0c01070ac4a0080280c46060083856008
  | 8, 1, 14 => 0x18acc0a0a018180200800014140301004880070001414033b8041c007028280606008394800845814142f0181802008028285e0303005280080282b5c03030041c00800014140303038001a7000e40a0a018081c007028290803030041c008028280606d68041c00847814142f0181802008598141403010041c0080280c0c01070ac00b280001414031c0041c0070282806010707f58008
  | 8, 1, 15 => 0x2cc1403030041cb27000141402008381000702bac1403030048c00800014140d0181802007029e01426030041c0080c014142f01818020e802a781403008383e00800014142f0180802007028284403030041c00802a541403030041c0080280c0c0200838560080001414031f0041c0074581414060083810008188141403030043e008000e462050500c0c00702828fa030300400198
  | 8, 2, 0 => 0xc014142f018180200800014f003030041c5070500c4606008384a008308141403008383e0080000c0c01070ac4a007051600606008384a008028280606d80041c0080280c0ca800838560080500cec06008384a0080282806010707c007c8000c40a0a03004100070002806010707c4a00702a7806060083856008028280c01070235e0080c0e40a0a018181c0083c0280606008384a008
  | 8, 2, 1 => 0x4581414031f0041c0080282807b2030041c0080001414480181802007188141403008383e008029e00606010041c00802ab01403030041c008000141403032081c0070282806010707c100080c22c0a0a01818020e830814060600838560080282806010707f620080c014140600838100081c8141403238181c008000141403030056c007028282803010041c0080280c0c01070ac007c8
  | 8, 2, 2 => 0x500c0c02008384a008028298603030041c008000144403030041c00718815e40a0181802008000152a03030041c0070280c4606010041c008028280606008ac001981881406060083856008000600a0a01808020e70280c0c010702056008000282003030041c00702bc81403010041c00851014140303004001980282aee03030041c008000e40a0a018183c007598141403030043c008
  | 8, 2, 3 => 0x2bac1403008383e00802ed41403030041c0080280c0ca1008385600818814140303007140081c8141403030383e0080001414060087810007da0141403030041c00802828fa03010041c008d98141403030041c00845814140303004860081cacc0a0a018181c00802828fa03030057a00802bac140303005e800802828060200e281c00802828060600894001980006062050500c0c017
  | 8, 2, 4 => 0x59814140600838100080001414030300546007028280660030040019802828060200838005085101414033b0041c008028285e03030043e00802bac0606008385600802ed81403030041c0080500c0ca8008384a008000e40a0a1780c0c0076c8141403030041c00859814142f0181802008000141403010048600718814147d0181802008002280a0a018181c0074f0280606008384a008
  | 8, 2, 5 => 0xe40a0a0303810007510141458018041c0080500c0c0107094007c800014140300a0c3e007000142803010041c007
  | 9, 0, 0 => 0x188141403030041c0080282806060083810008308141403030041c00802828060600838007c8000280606008384a007028280606540041c00802a781403030041c008028280606010041c0080282806060083800b28028280623030041c008000140606008385600702828b003030041c008028280676030041c008000141403008383e007029e01403030041c008028280660030041c008
  | 9, 0, 1 => 0x141406008381000700014142f0181802007028280606008383e008000e40a0a018181c007598141403030041c008000141403030043c0070c0141403030041c008000c40a0a0181802007000141403010041c007458141403030041c008028285e03030041c0080282806060083800758028280789030041c008000141403030040019702bac1403030041c008028280606508041c008
  | 9, 0, 2 => 0x28280606008384a0080282806060083856008510141403030041c008000141403030048c0070282806060083800508000141403030048600702828fa03030041c00802828060600e281c008000600a0a01818020e702bc81403030041c008028282803030041c008
  | 10, 0, 0 => 0x141403030041c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe00e6000000fff0000000e339c0003f00fc3fc0000ff00ff0003fffc00000000000ffffffffff0000000e00e6e339b2fff0000000e339c00fc000ffc000000ffff000ffc00ff03f000000000000000000003ff00038f8003e3cfc0f0f0f0cfc3e0f3fffffffffff00000000000000000
  | 0, 1 => 0x3ff8003e3cfc0f0f0f0cfc3fff3e00e6e339b2e38ccccccae339ccae00e6000000fff0000000e339c00fc0e6000000e380000000fff9c0000000ffffff000fffffff0039cfffffff000000fff0000000fffff0000000fc3980000ff00ff00039cfc03fff003ffffff0000fff003ff00
  | 0, 2 => 0x3ff8003e3cfc0f0f0f0cfc3fff303f000000000000000000003ff00e00e6000000ffffffffffe339c0000000000000fff0000000000000003fff003fff000ffff000003ff0003ff8003e3c00000000000000000fc0ffffffffffffffffffffc00ff00000000000fff00000000000000
  | 0, 3 => 0xfc0ff03c03ffff00ff00fffc00031ff191cc64d1c733333351cc6335fc0ffffffffffffffffffffc00fffc000000000fff0000000fff9c00fc0e6fff9b2e380000000fff9c00038f8003e3c00000000000000000e00e6e339b20000000000000000000000000000fffffffffffffffff
  | 0, 4 => 0xe03980000ff00ff00039cc8fc000ffc0000000000000ffc0000fffffffffff0000000000ffffffffc0e6ffc000fffffff000fff9cfffc0000000000000000000ffc000003f00000000fff0000000003ff0000000000000000f0f0000fc000f3fc0e6000000fff0000000fff9c00
  | 0, 5 => 0xfc0e6fff9b2e38ffffccafff9cff00000000000000ffff000ffc00ff00000000000ffffffffff0039c00e00e6000000fff0000000fffff0000000ffffff000fffffff00000fffc000e03980000cc00cc0fff9cc8fc0e6fff9b200000000000000000fffff000000000fffffff00000ff
  | 0, 6 => 0xfc0000000000000000000fff9c0003fff003fffffffffffff003fffffc000ffc000000ffff000fff9cffe00e6e339b2e380000000e339c0000000000000fff00000000039c00fc0ff03c03f000ff00ff0ffc0003e00e6e339b2ffffffffffe339cca0000000000000000000000039c00
  | 0, 7 => 0xe0003830e00f0f0c08fc39cf303f00000000000ff00ff0003ff00e00e6e339b2ffffffffff00000001ff19ffffff000fffffff1cc63ff000fffc003ffffff0000f00000fce00e6000000fff00000000000000038f8003e3cfffffffffffc3e0f303f00e03980000cc00cc0003ffc8
  | 0, 8 => 0xffff000fc000f3e00e6000000e380000000e339c00fffffffffff000ffffffffffffff0000000000000000000000039c0000000e03980000cc00cc00039cc803f00fc3980000ff00cc0003fffce3fe6000000fff0000000e33ff0000000e03980fffcc00cc00039cc8
  | 0, 9 => 0xe03980000cccccc00039cc8fc0e6ffc000e38ffff000fff9cff03f00e03980000ff00ff0003ffc800000000000000ff00ff00000000fc0e6000000e380000000fff9c00fc000ffc000000ffffff0ffc00ff038f8003e3cffff0f0f0cfc3e0f3fc0e6fff9b2000ffff000ffc00ff
  | 0, 10 => 0x3f00fc3fc00000000000003ff00e00e6ffffff000fffffff00000ffe00e6e339b2fffccccccae339ccafc0e60000000000000000ffc00000000000000000000000000039c0003f0003c03f00000ff00f003ff0300000fffffffff000000000000fffffff00000000000000000000000
  | 0, 11 => 0xffff000fc000f3e00e6e339b2fff00000000000000fff000000000000000000fffff00fc0000000000000000000fff9c00fffe6000000e380000000fffff0000000fc3980000ff00cc00039cfc00000fc0000ffffffffff00000fcfff00ffffc0000ffffff0fffffff
  | 0, 12 => 0x3f00fc3fc0fff00ff00fffc000303f00000000000ffff000003ff00fc0e6000000fff0000000ffc000000000000000fff00000000039c00fc000ffc000fff0000fff003ff00fc0e6fff9b2e38ccccccafff9ccafc000ffc000ffffffffffffc00ff00000000000000ffff0000000000
  | 0, 13 => 0xfc000003fff0000000fffffc0000e00e6e03980fffff00ff0e339cc8fc0e6fc3980e38ff00cc0fff9cfc000000000000000000000fffffff00000000000fffff00ff0000000003f19ffffff000fffffff00063ff03f00fc0000000ff00000003fffc03f19ffffff1c7fffffff00063ff
  | 0, 14 => 0x3f00ffffff000fffffff003fffffffffffffff000ff00ff0003fffc03f00fc3fc000000000000000000fc0e6e339b20000000000ffc0000038f8003e3cfff0000000fc3e000e00e6000000e380000000e339c00fc000ffc000000ff00000ffc00fcfc0e6000000fffffffffffff9c00
  | 0, 15 => 0x38f8003e3cffff0fff0ffc3e0f3038f8003e3cfc0fffff0cfc3e0f3fffffffffff000ffff000ffc00fffc000ffc0000000000000000000000000e03980e38cccccca0039cc803f00fc3fc0000ffffff0003fffc00000e03980000ff00ff0003fffcffffffffffffff0000000fffff00
  | 1, 0 => 0xe339b2000cccccca0039cca00000000000ffffffffff00000ff000e60039b2e380000cca0039c0000000000000fff0000000fffff00fc0ffe3f9bffffccffccffff9ccb03fff003fffffff0f0ffffc3fff3e00e6ffffffe38fffffffe339cfffc0ff000000fff0000000fff9c00
  | 1, 1 => 0xfc0e6fff9b2fffffffffffff9cffe00e6000000e38ccccccae339c00fc707ffc1c3000000000003c1f0cfc0e6fff9b2e38ccccccafff9cfffffff000000fffffffffffffff00038f8003e3cffffffffffffffffffc0ffe3f9bfe38ccccccafff9ccb038f8003e3cffff0f0f0cfc3e0f3
  | 1, 2 => 0x3f00fcffcd000ff33ff5003fffd00000000000000f0f0000fc000f3fffff000000fff0000000fffff0003f1900064d1c7000033500063001ff001cc64000033333301cc6335fc0e6fff9b200000000000000000038f8003e3cfc0f0f0f0cfffffff1ff191cc64d00000000001cc6335
  | 1, 3 => 0x3ff8fc3ffc00000000000000000fffffffc000fffffff000fffffffe00e6e339b200000000000000000fc0e6e339b2e38ccccccafff9ccae00e6fff9b2e38ffffccae339cffe00e6ff39b2e38ffccccae339cfee00e6e339b2fffccccccae339cca03f00ffffc0000ffffff0003ffff
  | 1, 4 => 0xfc000ffc000000ffff000ffc00ff03ff8003e3cffff0f0f0cfc3fff3e00e6e339b2e38ffffccae339ccafc0ff000000fff0000000ffc00001ff190000001c700000001cc630003f00fc3fc0ffffffffff003fffc00000000000000ff00ff00000000e00e6e339b20000000000e339cca
  | 1, 5 => 0xfc0ffe339b2fffccccccafff9cca03ff9003e7dfc7f0f0f3dfc3e3f300000fc3fc0000ff00ff000000fc03f00fc3fc0fffff00ff0003fffce00e6e339b2000ffff0000000000e00e6e339b2e38cccccca0000000e0000e33980000cccccc0e339cca00000fc0000000ff0000000000fc
  | 1, 6 => 0xfffff0000000000000000fffff0003f001c06400003300330000633403ff8003e3c00000000000000000fc000000000000ffff000ffc00f3fffffffffffffffffffff00000000000000000000000000000000000038f8003e3cfc0f0f0f0cfc3e0f3e00e6e339b2fffffffffffffffff
  | 1, 7 => 0xfff0000fff003ff0000000000000e3800000000039c00e00e6e339b2000cccc000e3000ca03f001c06401c73333335000633400000e0398000000000000000000e00e6e30000e38cccc000e339ccae00000000000000000000e339c00fc0ff03c03ffff0000000ffc0000
  | 1, 8 => 0xfffff1fc67f0000000000ffc6337e00e6e339b2000cccccca00000ca1ff191cc64d00033330001cc0035fffff003e3c00000000000000000fff00ffc000000ffff000fffffffe00e6e339b2e38ccccccae339cca038f8003e3cffff0f0f0cffffff3fc0e6fff9b2e38ffffccafff9cff
  | 1, 9 => 0xfffffffffff0000000000fffff00e00e6e339b2000ff00ff00039cc8fc0e6fff9b2e38ffffffafff9cfffc0ff000000fff00ff00fffc0000fc0e6ffffffe38ffffffffff9cff038f8003e3cfc0ffffffffc3e0fffc0e6fff9b2e38ccccccae339cca038f8003e3cfc0fff0ffcfc3ffff
  | 1, 10 => 0x3fff003ffffc0f0f0f0cfc3fff3000e60039b2ffffffffff0039c00fff00000000fff0000000fffff001ff191cc64d0000000000000000003f001c0640ffffffffff0006334e00e6e339b2fffccccfffe33ffcafffff03c03ffff0000000fffff03fc0ff03c03ffff00ff00fffc0003
  | 1, 11 => 0x3fff003ffffff0000fff003ff0000000000000000fffffff00000ffe00e6000000e38ffff000e339c0003fff003ffffc0f0f0f0cfc3e0f300000ffffff000fffffff00000ff03800003e00000ffffff0fc3e0f300000ffffffffffffffff00000ff00000000000000fffffff0000000
  | 1, 12 => 0xfff19ffc64d000ffff000ffc63ff03f00fc3fc0000ff00ff0003fffcfc000fff980000ffffcc0fff9cff03f191cc64d1c73333335000633503f00000000ffffffffff003ff0000000e03980ffffffffff0039cc8fffff000000fff0000000003ff00e0000e30000000ffff000e3000ca
  | 1, 13 => 0xfffff003e3cffffffffffffffff3038f8000000fff0000000fc3e000fffff03c03ffff0000000fffff00fc0ffe3f9bfe38ccccccae339ccaffffffc3fc0fffff00ff0ffffffce00e6e3f9bfe38ccffccfe339ccbfffffffffff000fffffff00000ffe00e6e30000fffffff000e339cca
  | 1, 14 => 0xe00e6e339b2000cc00cc00039cc800000ffffff000fffffff00000ffffffffff9b2fffffffccafffffffe00e6e03980e38cc00cc0e339cc8000e60039b2fff0000fff0039c00fffffe339b2fffccccccafffffcafff19ffc64d000ffff000ffc00ffe00e6e339b2fffccccccafffffca
  | 1, 15 => 0xfffff000000fff0000000ffc0000038f8003e3cffff0f0ffffc3fff3fc000ffffff000fffffffffc00ff00000ffc000000ffff00000000ff03f000000000000000000003ff00fffffffffff0000000000003ff00fc0e6000000e38ffffccafff9c00e00e6e339b2fffccffccfe339cca
  | 2, 0 => 0x3c03f00000ff00f0000003e00e6e33fffe38ccccfffe339ccafc0ff03c000fff00ff000ffc0003e00e6e339b2e38fffffffe339cff038f8003ffffc0f0f0ffffc3e0f3fff00ffc640000ffff330ffc63ff000000000000000000000fffffff03f00003e00000ff00ff0003fff0
  | 2, 1 => 0xfc0e6fff9b2ffffffffffe339cca00000ffffc0000ffffff000000ff00000fc3fc0000fffffff00000fcfc707ffc1c30000f0f0f303c1f0ce00e6e339b2e38ffffccaff39cfb1ff190000001c733333351cc6300038f8003e3cfffffffffffc3e0f303ff8003ffcfc0f0f0ffcfc3fff3
  | 2, 2 => 0xfc0e6ffc000fffffffffffff9cfffff00fc3fc0000ff00ff0ffffffce00e6ffffffffffffffffe339cfffc0e6fff9b2fffffffccafff9cffffffffffffffff00000000000000fffff0000000000000000ffc0000e00e6e339b2000ffff000e3000cafc000000000fff0000000ffc0000
  | 2, 3 => 0xfc0e6fff9b20000000000fff9cff03fff003e3cffff0f0f0cfc3fff3fc000fff980000ffffff0fff9cffe00e6e339b2fffccccfffe339cca00000000000e38ffffcca0000000e00ffe339bffffccccccfe339cca03f00fc3fff000ff00fff003fffc03f19003fff1c70000fff0006300
  | 2, 4 => 0x3f1900064dfff0000fff003ff00038f8003e3cfc0fff0ffcfc3e0f303f00ffffff000ff00ff0003fffffc0ff03c03f0000000000ffc0003fffffffffff0000000000ffc0000e00e6e339b2e38ffccffae33fffefc000ffc000000fffffffffc00ffe00e6e339b2ffffffffffe339cca
  | 2, 5 => 0xfc3980ffffffffff0039cfce00e6e339b2e38ffccffae339cca00000fc0000000ffff000fc000ffe00e6ffffffe38ccccccae339cca03f190000001c700000000006300fc0e6e339b2fffffffffffff9cca000e0003830e38ffffccafc380f3fc000fc0000000ff00000ffc00fc
  | 2, 6 => 0xfc0e6e339b2fffccccccafff9ccafc0ff03c03ffff000000fffc0003e00e6ff3ff2e38ffccffae339cfe03f1900064d00000000000006300ffffffffffffffffffffffc3e0f300000fc3fc0000ff00ff00039cfc03fff003ffffff000000f003ff00e00e6e339b200000000000000000
  | 2, 7 => 0x3fff0000000fff0000000fffffffffffffffffffffe339ccafc0e6fff9b2000ff00cc00039cfce00e6e339b2e38fffffffe339cca03f00fc3fc0000fffffff003fffcfffff00003ffff000000ffffff00038f8003e3cffff0f0ffffc3e0f3e38fee33fbe00000000000000000
  | 2, 8 => 0x38f8000000fffffff000fc3e0f31ff191cc64d000330033000063341ff1900000000000000001cc630000000e03980000ffffcc00039cc8038f8003e3cfc0fffff0cfffe0fffc0e6e3f9b2e38ccffccafff9ccbfc0e6fff9b2ffffffffff0000000fffff000000fff00000000000000
  | 2, 9 => 0x3ff8003e3cfffffffffffc3fff3fc0e6fff9b2000ffff000fff9cfffc000ffc000000fffffffffc00fffc007ffc1c303f0f0f0f303c000c038f8003e3cffff0fff0ffffe0f3e00e6e339b2e38ffffccafff9cfffffffffffffe38ffffccafff9cff1ff19000000ffffffffff1cc6300
  | 2, 10 => 0xff00003ffff000000f000000003f00ffffff000ff00ff0003fffce3fe6ff3ff2ffffffffffe33fffe03f000000000000000000003ff00fc0e6fff9b2000ffff000ffc00fffc0ffe3f9bf00000000000000000e00e6ff39b2ffffffffffe339cfee0000e33980000ffffff0e339cca
  | 2, 11 => 0xfc000fff980fffffffffffff9cff00000000000fffff00ff000000001ff191cc64d0000000000fffffff1ff19ffffff00000000001cc63ffe00e6ffffffe38ccccccae339cff1ff191cc64d00033333351cc6335fc0e6fff9b2e38ffffcca0000000038f8003e3c000ff00ff0003e0f0
  | 2, 12 => 0x3800003e00000ff00ff0003e0f003fff003ffffff0000000003ff0003fff003fff00000000000000000e00e60000000000000000e339c00fffffffc000fff0000000fffff001ff191cc64d1c7333333500000001ff191cc64d1c700003351cc6335fff19ffc0001c7ffff000ffc63ff
  | 2, 13 => 0xe00e6e339b2e38ccccccafffffff1ff191c06401c733003301cc633403f00fc3fc0000fffffff003ffff00000000000fff00ff00fffc0003ff8f8fffe3cfffffffffffffe0ff03ff8000000fff0000000fc3ff001ff191cc64dffffffffff000000003ff8fc3ffcfffffffffffc3ffff
  | 2, 14 => 0xfffe6fffff2e38ffffffaffffffffffffe339b2fffffffffffffffcafc0ffffffff000fffffffffc00fffc707ffc1c303f000f00303c1f0c03f000000000000000000003ff00e00e6e339b2fffccffccffff9ccb000ffffffffffffffffff00000ff03fff003fff0000000000003ff00
  | 2, 15 => 0xfc3980e38ffffcca0039cfcffffffffffffffff00ff0ffffffcfc0ff030032fff00cc00affc000203fff00067ffff000033f0006300038ff003e3fffff0f0f0ffc3e0f3e00e600000000000000000000000e00e6ffffff00000000000000000fc000ffc000ffffffffff0000000
  | 3, 0 => 0xffffff0000000000000000000000ffffff000000000000000ff038f8003e3cff8fffffcefc3e0f31ff191cc64d1c700000001cc63001ff191cc0001c733330001cc6335038f8003e3c000ffff000fc000f303f1900064dffffffffff0006300fc0e6fff9b2ffffffffffffc00ff
  | 3, 1 => 0xffffffffffffffccccccafffffcafffff000000ffffffffff0000000ffffffc0000fffff00000ffffffc00000000000ffffffffff0000000fc000000000ffffffffffffc0000fffffffffffe38ccccccae339ccae3fe6ff3ff2e38ffccffae33fffe038f8003e3cfc0ffffffffc3e0f3
  | 3, 2 => 0xfffffffffffffffffffffffc00fffffffffffffe38ffccffae33fffefffff0000000000000000003ff00fff00ffffc0ffffffffffffffffffff00ffffc0000ffff000ffc00fffffff000000fffffff000fffff00fffff0000000000000000fffff0000000000000000ff00ff0003fffc
  | 3, 3 => 0x3fff000000fff0000000003ff00fffffffffff00000000000000000fffff000000fffff00ff0fffff00fffffffc000000ffff000ffc00ff00000000000fff0000fff0000000e38fee33fbeffffffffffff3fcfbfffffffffff000ffff0000000000fffffffffffffffffffff003fffc
  | 3, 4 => 0xfffffffffc0fffffffff0fffffff03f00fc3fc00000000000003fffcfffffffc000fffffffffffffffff03fff003fff00000000000000000000001cc64d00033333350000035fffffff3ff2fffffccffaffffffe00000000000000ffff000ffc00fffc0ff03c03f00000000000000000
  | 3, 5 => 0x3f00003fc00000000ff0003ff00fffffffffff000ffffff0ffffffffffffffffff000ff00ff0000000000000000000fff00ff00f0000000ffffffffffffffffffffffffff00fc000ffc0000000000000ffc00fffc000ffc000fffffff000ffc00fffff00ffffc0000ff00ff0003fffc
  | 3, 6 => 0xffffffc3fc0fff0000000fffff00ffffffffffffffffff000fffffff03f00fc3fc0ffffffffff0000000ffffffc3fc0ffffffffffffffffcffffffc3fc0000ff00ff0003fffcfc00003c00000000ff000ffc0003fffffffffff000ff0000000000fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfbff7481080fff5555550effff5c4bf22fc3fc0249ff00ff0257fffc9249592a56bffffffffff4a94a00f2df7f3bdfbffffffffffebbdecafd248ffca14492ffff000ffca5ff4bf224810802495500550257ff5c278f8257e3cfc0f0f0f0cfc3e0f3fffffffffff924aaaaaaf90210a3
  | 0, 1 => 0x6fffa6d7ebcfc9f5f0f5cfd7ffffe09e6e339b2e38ccccccae339ccaf2df7401080fff5555550ebbde48fdbee481080eba5555440fffbd5c40922f7ffff208eeaaeef2139cebfffff481080fff5555550fffff5c4bf22fc3fc0249ff00ff0257fffc02db70035ebb6d0000fff0035a00
  | 0, 2 => 0xffffa6d7ebcfdbf5f5f5cfffffffdbf224810806db55555506ffff5cf2df7d2b5ebffffffffffebbde4892495000000fff55555504a94a0090922929080492ffff0004aa1000fffffffffff924aaaaaaf90210a3240ddb7ef7f924aaaaaaf90000a39249592a56bffffffffff4a94a00
  | 0, 3 => 0xb40dd03c03fdb600ff00fda800031f6191cc64d1c733333351cc6335b40ddb7ef7fdb6aaffaafda800a3fffff481080fff5555550fffff5cfdbeefffbb6ebaffffccafffbdffb7cfdb7ff7f924aaaaaaf90200a3e09e6e339b2820888888a8021082000000000006db55555506fdef5c
  | 0, 4 => 0x42d22f03dc0249ff00ff0213dec8fd248ffca14492ffff000ffca5ff6db6a6d5a940000000000b56b5fffffffffda94fffffff550ffffffffd2484800004925555000ffca55cdbfb7481080fff55555506ffff5cfd2486d4a14492f5f5000ffca5fffffff481080fff5555550fffff5c
  | 0, 5 => 0xfdbeefffbb6ebaffffccafffbdff25048254a14492f5f5000ffca5ffd2db7d2b5ebffffffffff6bbde48e09e6401080efb5555550effff5c00000b7ef7f000aaaaaaf00000a3fdb6ae8398069add55cc0fffbddcfffffffffff924aaaaaaf90210a3fffff48108092400000009021000
  | 0, 6 => 0xfdb6a48108069a5555440fffbd5c02db70035ebb6d0000fff0035a00fdb6affda9469affff440fffbdffe09e6e339b2e38ccccccae339ccadbfb7481080fff55555506ffff5c26448916554249ff00ff09014a03f2df7f3bdfbffffffffffebbdeca4bf224810802495500550257ff5c
  | 0, 7 => 0x6dbea6d7ab4e88f5f0c48fd7bdff4bf22d835c0249ff00ff0257ff5cf2df7f3bdfbffffffffffcab5a820d208bfef7f000aaaaaaf14421b749295fc0a2b924ff0000f254a5fcf2df7401080fff5555550cab5a00b7cfdb7ff7ffffffffffffebeaf34bf22e83980249dd00dd0257ffdc
  | 0, 8 => 0xb5048b7ca14492ffff000fe8a0f3e09e6401080e384444440e339c486db6a6d5a940000000000b56b5ff4092240108020844004402139c4840922e03980208cc00cc02139cc84bf22fc3b80249ff00dd0257fffcfbff7481080fff5555550effff5cd2db7e03980fffdd55dd06bbdec8
  | 0, 9 => 0xc0922e23980618cccccc06339cc8fdbeeffda94ebaffff440fffbdff4bf22f83dc0249ff00ff0257ffdc9249592a56bb6dffaafff0014a00fffee481080efb5555550fffff5cff648ffef546dbffffff0ffdefffb7cfdb7ff7ffffffffffffebeaf3fdbeefffbb6cb2ffff88affeb5ff
  | 0, 10 => 0x4bf22fc3fc0249ff00ff0257fffce09e6f7ffff820aaaaaaf80210a3f2df7f3bdfbffffffffffebbdecafdbee481080cb25555000ffeb55cc092240108061844444406339c484bf224bd0bf24955aa55f257ff5f92495254a14fff55555504a94aa3fffff48108092400000009021000
  | 0, 11 => 0xfd248ffca14492ffff000ffca5fff2df7e339b2fffddddddacab5a82fff6a4810806db5555550fffff5cfff6a4810806db5555550fffff5cfffee481080efb5555550fffff5c49b22fc3b80208ff00cc0257bdfcdb695feaf6bffffffffff6fdeffcfff6affffd46dbffffff0fffffff
  | 0, 12 => 0x4bf22fc3fc0492aa55aa04aa10a0dbf22da90806dbffff5506ffff5cfffff481080fff5555550fffff5cd2db7401080fff55555506bbde48fd248ffca14249aaaa5509014aa3fdbeefffbb6ebaffffccafffbdffff6ddffef7fffffffffffffdefff90000928000492ffff0004a80000
  | 0, 13 => 0xfd24848256b4925555aafffca55cf2df7f03dc0fffff55ff0ebbdec8fdbeefc3b80ebaff55cc0fffbdfc9249592a56b924aaaaaaf254a55c9249592a56bffffffffff4a94a0000000b7ef7f000aaaaaaf00000a34bf22fc1a80249ff00550257fffc02411b7ef7f145aaaabbf00042a3
  | 0, 14 => 0x4bf22ffffff249ffaafff257fffffffffffffffb6dffaafffb57ffff4bf22fc3fc0000aa00aa000210a0fdbeeeb39b2cb2dddd88affeb5deb7cfdb7ff7ffffffffffffebeaf3f09e6401080eba5555440ebb9c48fd248ffca14492ffff000ffca5fffffffdab5ebfffffffffffffff5c
  | 0, 15 => 0xb78fd27fe3fff6f0fff0ffebe0f3b78f8b7fe3cfd2fffff0cfebe0f3fffffffffffdb6ffffaafffeb5fffd248ffca14000aaaa00090000a3c09a6e239a2e38cccccca6339cc8dbf22febfc06dbffffff06fffffc40922e03980249dd00dd0257ffdcffffffffffffffffffffffffffff
  | 1, 0 => 0x40922e339b2208cc88cca2139cca9249592a56bffffffffff4a94a00009a60031a2a280000cca0031800000000000006db55555506fdef5cf49ffe3f9bffbeccffccffbb9ccb27dff257ffffedf0f0ffffc3faf3e09e6f7ffffe38eeeeeefe339cebf49ff401080fbe4455440fbb9c48
  | 1, 1 => 0xffffffffffffffffffffffffffffe09e6c231a2e38ccccccae339c48483024800800000000000014150cedbeeef7bb6e38ccccccaf77bdfffffffdab5ebfffffffffffffff5c278f8257e3cfdbf5f5f5cfffefffe49eee379b6e38ccccccaf339ccbb7cfd257e3cffff5f5f5cfebeaf3
  | 1, 2 => 0x4bf22fcffcd249ff22ff5257fffd6d2486d4a14480f5f0000fd4a5fffffffdab5ebfffffffffffffff5c02411000449145000033500042001f6081cc6440c333333301cc6335fdbeefffbb6820aaaa88a90210a3278f8257e3cfc0f0f0f0cfd7e5ff0d2080c420400000000001442135
  | 1, 3 => 0xfffffffffff924aaaaaaf90210a3fffffffda94fffffff550ffffffff2df7f3bdfb924aaaaaaf8021082fdbeeeb39b2ebaddddccafffbddee09e6f7fbb6e38eeeeccae339cebe9be6ff3bb2e38ffccccae77bdfef2df7e339b2fffddddddaebbdeca4bf22ffffd4249ffaaff0257ffff
  | 1, 4 => 0xff6ddffef7fdb6ffffaafffca5fffffff6d7ebcffff5f5f5cffffffff09e6f3b9b2ebaffffccaebb9ccab40dd000000db60055000da800001f6190800001c711111101cc6314dbfb7febfebffffffffff6fffffc02400902540249ff00ff00014a00609626118900000000000a1294ca
  | 1, 5 => 0xf49ffe339b2fbeccddccafbb9cca27cf9257e7dfc5f0f0f3dfc3e2f300000b42f40000aa00aa000000a0dbfb7fc3fc0fffff55ff06fffffcf09e6f3b9b2cb2ffff88acaa1082e09e6e339b2e38ccccccac231882e0962e33990618cccccc0e339cca49200fc0a00000ff00000254a5fc
  | 1, 6 => 0xfffff481080fff5555550fffff5c0b6001c0640041330033004463346fffa6d7ebc900a0a0a0c90210a3fd248ffca14492ffff000ffca5fffffffffffffffffffffffdab5aa39249592a56b924aaaaaaf0000000b7cfdb7ff7ffe4fafafaffc3e0f3e09e6e339b2efbddddddaeffffde
  | 1, 7 => 0x24900005500014a00c09a6401080e3844444406339c48e09e6e339b2c30cccc88ae3294ca1b6111c86491c733333350cc633440922e0398000088008800021080e09e6e31890e38cccc440e339ccae09624010806184444440e339c48b40dd03c03fdb600ff00fda80003
  | 1, 8 => 0x2d2480d421400000000009442137e09e6e339b2820888888a80210821f6191cc64d18633332251cc2135fffffffffff924aaaaaaf90210a3fff6affda946dbffff550ffffffff2df7f3bdfbf3ceeeeeefe339cca278f8257e3cfdbf5f5f5cfffefffffffffffffffbeffffeeffffbdff
  | 1, 9 => 0x6db6a6d5a940000000000b56b5fff2df7f3bdfbb6dffaafffa13decafffeefffff6efbffffffafffffffb40dd02802bdb600ff00fda80000fdbeeffffffebaffffeeffffbdff278f8257e3cfc0f0f0f0cfc3e0f3fdbeefffbb6e38eeeeccaf339ceb278f8257e3cfc9f5f0f5cfd7efff
  | 1, 10 => 0x279fa257ebcfc0f0f0f0cfc3f0f392db792b5ebffffffffff4ab5a00fffff481080fff5555550fffff5c1f6191cc64d104222222510000219b6959ea76bffffffffff4ed6b34e09e6e339b2e79ccccddae33decafffff495094fff5555550fffff5f240480140144920055000da80003
  | 1, 11 => 0x92200108024900005500035a000000000000000000000000000000f09e6d29080ebaffff440ebb9c4827dff257ffffe4f0f0faffc3f0f300000254a14000000000000000a3b7c68b7ff546dbffffff0febeaf392495b7ef7fffffffffff4a94aa30000092a56b000aaaaaaf0000000
  | 1, 12 => 0xfd248ffca14492ffff000ffca5ffdbfb7febfebb6dffaafff257fffcfdb6afffb9469affffcc0fffbdff0241114c64d14522223350004221dbfb7dab5ebffffffffff6ffff5cd2db7f2bdebffffffffff6bbdec8fffff481080fff5555550fffff5cf0040f38810492ffff000eb884ca
  | 1, 13 => 0xffffffffffffffffffffffffffffb7cfd001000fff5555550febea50fffff4bd0bffff55ff55ffffff5ff49ffe3f9bff3ccceeccff339ccbffffffc3fc0fffff55ff0ffffffce09e6e3f9bfe38cceeccfe339ccbfffffffffff924aaaaaaf90210a3f2df7f39890fffffff550ebbdeca
  | 1, 14 => 0xe09e6e339b2a28cc88ccaa139cca92495b7ef7f924aaaaaaf00000a3ffffffffbb6fffffffddafffffffe09e6e03980e38cc44cc0e339cc802db70035ebb6d0000fff0035a00fffffeb39b2fffddddddafffffdeff659ffce5d596ffff225ffca5ffe09e6e339b2efbddddddaeffffde
  | 1, 15 => 0xfffff481080fff5555550fffff5c278f8257e3cfc9f0f0f5cfc3eaf3fd248ffef7f492ffffaafffca5ff00000b7ca14000aaaa00000000a3dbfb7dab5ebb6dffaafff257ff5cfffffffffffb6dffaafffb57fffffdbeedab1a2ebaffffccafffbd5cf09f7e3b9bbfbeccffccfebb9cca
  | 2, 0 => 0x3c03f00000aa00f0000003e09e6e33dfbe38cccceefe339ccab40dd03c014db600ff000da80003e09e6e339b2e38ccccccae339cca278f8257f7ffc0f0f0faffc3e0f3ff648ffce544d3ffff330ffce7ff000000000000000000000254a55c4bf22fc3fc0249ff00ff0257fffc
  | 2, 1 => 0xffffffffffffffffffffffbbdeeb00000b7ef54000aaaaaa000000a300000b6af6b000aaaaaaf00000a048302da81c30000a0a0a3014150cf59eef7fbb6ebaffffccaffbbcfb1f6191884491c733333351cc6314278f8257e3cfdbf5f5f5cfebeaf327dfa257ffcfc9f0f0ffcfc3faf3
  | 2, 2 => 0xfffffffffffffffffffffffffffffff6afc3fc06dbff55ff0ffffffcf2df7f7ffffffffffffffebbdeebffffffffbb6fffffffddaffffffffffffffffffffffffffffdab5aa3fffff481080db65555000ffeb55cf2df7f3bdfbdb6ffffaafeba94caff6dd480000fff5555550ffdef5c
  | 2, 3 => 0x6db6a6d5a940000000000b56b5ff27dff257ebcfedf0f0f5cfc3faf3fff6affffd46dbffffff0fffffffe2df7e33dfbf7dccccfffe33deca9008492a122ebaffffcca4a90800e09f7e339bbf3cccccccfe339cca4bf22fc3feb249ff00fff257fffc0241100256b1450000bbf0004200
  | 2, 4 => 0x241100044934d00007750014a0027cf8b57f7cfc9fff0ffcfc3eaf34bf22fd7fd4249ff00ff0257ffff2404801401400000000009000003fffffffffffdb6ffffaafffeb5ffe09e6e339b2e79ddccddae77ffdefd248ffef7f492ffffaafffca5ffe09e6e339b2efbddddddaebbdeca
  | 2, 5 => 0xdbfb7febfebffffffffff6fffffce2de6f33df2e79ffccffae33decafd248ffca14492ffff000ffca5ffe09e6f7ffffe38eeeeeefe339ceb0241100000014500001100004200ffffffbbdfbfffffffffffffffdeb58ecb7fb36ebaffffccafeba8f3fd248fc0a00492ff55000ffca5fc
  | 2, 6 => 0xfffffeb39b2fffddddddafffffde240dd01403f924000000f9000003e09e6f73ff2e38eecceeae339cea0000000000000000000000000000ffffffffffffffffffffffebfaf340922f43fc0208ee00ee02139ce8009b70010ab924000000f00210006096261189000000000008021082
  | 2, 7 => 0x256b0000000aaf0000000ffffffffffffffffffffffbbdeebfdbeefffbb6a28ffaaccab57bdffe09e6f3bdfbe38eeeeeefe339cca4bf22febfeb249ffaafff257fffcfffff4810abfff555555ffffff5c27cfd257f7ffedf0f0ffffc3eaf3f7dfff7ffff924aaaaaaf90210a3
  | 2, 8 => 0xb7cfdb7da14fffffff550febeaf31f6191cc64d145332233514463350d20808000000000000001442114d0922f2b98069affffcc06bb9cc8278f8257e3cfd2f5f5f0cfffe5fff49eee3f9b6ebaccffccafbb9ccbfffffffffffffffffffffdab5aa3fffff481080fff5555550dab5a00
  | 2, 9 => 0xfffffffffffffffffffffffffffffdb6affda94492ffff000ffeb5fffd248ffca14492ffff000ffca5ff900059281430360a0f0a30280000278f8257e3cfd2f0f5f0cfebe0f3e09e6e339b2ebaddddccaeffbddeffffffffffffbeffffeeffffbdff9f69d9aa56bffffffffff5ed6b14
  | 2, 10 => 0x9500002b924000000f00000004bf22ffffff249ffaafff257fffffbff7ffbffbffffffffffefffffedbfb7481080b6d5500550257ff5cfffffffffffdb6ffffaafffeb5fff49ffe3f9bf92488aa88f9021083fbff7ffbffbffffffffffefffffef2d62f3bdd06dbffffff0ebbdeca
  | 2, 11 => 0xffffffffffffffffffffffffffff92495902540fffff55ff04a94a000d2080c42040000000000354a57d0d2082d4a14000000000014421b7e09e6e77bb6e38ccccccae339ceb0d2081cc64d00022222251442135fdbeefffbb6ebaffffccadab18a3b7cfdb7ff7fb6dffaafffb43eaf3
  | 2, 12 => 0x3c20b43f40249ff00ff0243eaf002db70035ebb6d0000fff0035a0027dff257fff924a0a0aaf90210a3609624010800000000000a129448fffffffda94fffffff550fffffff1f6191cc64d1c7333333518842210f6190c464d14500003351446335ff659ffca145d7ffff110ffce7ff
  | 2, 13 => 0xe09e6e339b2e38ccccccae77bdde1f6191c06401c733113301cc63344bf22fc3fc0249ff00ff0257fffc0000000000049200550004a80000ffefdffff7ffffffffffffffeffffffff481080fff5555550fffff5c9f69d9ee76fffffffffff5a94a21ffffffffffffffffffffffffffff
  | 2, 14 => 0xfffeefffff6efbffffffafffffffffffffbbdfbfffffffffffffffde24048b7ef7f000aaaaaaf90000a3d83074a8083036000f00303c150c4bf22d835c0249ff00ff0257ff5ce09e6e339b2ebaccddccaebb9cca00095b7ef7f924aaaaaaf00000a30092200108000000000000021000
  | 2, 15 => 0xd9ba6febba2ebaffffcca6ffbdfcffffffffffffffffffffffffffffb40dd030032db600dd00ada800020249500046b965000033f0004200278fd257e3ffe4f0f0f0ffc3e0f3e09e640108082000000008021000e09e6f7ffff820aaaaaaf80210a3ff6ddffef7fffffffffffda94aa3
  | 3, 0 => 0xb7ef7f000aaaaaaf00000a300000254a14000000000000000a3b78fcb7ff3effafffffcefebe8f31f6191cc64d1c733333351cc63351f6191cc2041c733331101cc6335b7cfdb7ff7fdb6ffffaaffeaa0f39249592a56bffffffffff4a94a00ffffffffffffffffffffffffffff
  | 3, 1 => 0xfffffffffffffffffffffffffffffffffdab5ebffffffffffdab5a00ffffffc1a80fffff55550ffffffc000000000006db55555504a94a00ff6dddaa56bffffffffffffdef5cffffffffffff3ceeeeeeff339cebebfe6ff3ff2e79ffccffae77fffe278f8b7ff7ffc0fafafaffc3e0f3
  | 3, 2 => 0xffffffffffffffffffffffffffffffffffffffff7dffeeffff77fffffffff481080b6d5500550b57ff5cfffffffffffffffffffffffffffffff6affffd4492ffffaa0ffeb5fffffffda9080fffffff550fffff5c6db6a4810800000000000b56b55c000000000002495500550255ef5c
  | 3, 3 => 0x2db7001080b6d00005500035a006db6a6d5a94000000000090210a3fffffd835c0fffff55ff0fffff5cfffffffda94db6ffff000ffeb5ff0249500256bb6d0000fff0014a00f7dfff7ffffffffffffffffbfefbfffffffffffdb6ffffaafdaa10a3ffffffffffffffffffffffffffff
  | 3, 4 => 0xfffffffffd4fffffffff0fffffff49b226c1a800000000000256b5fcffffffffffffffffffffffffffff02db70035eb9240000aaf00210000000014c64d00022222250000021fffffff3ff2fffffddffaffffffe0000000000049255550006fca55cb40dd03c03f92400aa00f9000003
  | 3, 5 => 0x2d220035c02490000ff00035a00fffffffffffffffffffffffffffffffffffffffb6dffaafff9035aa39009502802bdb600ff00f4a80000ffffffffffffffffffffffffffff6d2486d4a140000000000b54a5ffff6ddffca14fffffff550ffdeffffff6affffd4249ffaaff0b57ffff
  | 3, 6 => 0xffffffc3fc0fffff55ff0ffffffcffffffffffffffffffffffffffffdbfb7febfebffffffffff4ab5aa0ffffffebfebffffffffffffffffcffffffc3fc0b6dff00ff0b57fffcb404803c01449200ff000da80003fffffffffff924ffaaaafb56b5ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 439 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 439 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 439 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 439 then wireAt i else 0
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
  | 5 => 3
  | 6 => 125
  | 7 => 1312
  | 8 => 804
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc0b5636835dfac0e2bdefe9a
  | 6, 0 => 0x77d61bf5775de17576a5174876503347758f651e708618ce6cf2fabe6b6d1210690b69b168fd4959682ea22967ec149166f10473662306ed60e75f9b5fd774765a6bf88c56f498c252f082465234f8ed509eceee5055d7dd4c0251464ae46dbe48384c26481a4f0247a68f894441b6fa433ce21e42b6d5f54256378b406287994014bd2340014c873dc1b6d93db75edb38c89000365eb38c346ca1812eedfdc62edaf1e62adc488729021a7423916ad322a94cdf20081c341ff927501deb2bdb1b6cbf4317d11c951780bde3175c635715ed4b27134479830c04c10407035de806bf438a0669dfa30666d20905be174f04382ea100b73fac009c1dbf005b62dc
  | 6, 1 => 0xf98a37d9f8cf69ecf60b8b18f3144b97f062199befd46f92ef6a9e89ee602df1e8814dfae7a769c4e5cd3bb1e557194fe4e22816e451d096e3320c1fe10368b7dcc4488ddafb0c80da6b1fdfd8df1580d8cc6918d69fdc9fd3356cd7d1f40169d1ef791cd18caeb5c8e6b095c7509e00c70c57e5c687442cc630d41fc602d678c179a1d2c075b5cabfce7391bdd32598bd885560bc558005b8c443e1b48073d6b477322bb27a8c3faa56d0f2a915b9e3a7976b08a6f67daba1be75699e3a1f7d9825a99096804915917de16e914badec90ec19bd8f9d9a658ed357c085387e69818291eb816124ca7f26a7247da0be767c1d93cf
  | 7, 0 => 0xc51f0e90c5044100c3670f10c0893570ba10a2d0b6823d50b5267ab0b4e86960ae507220ad222a80ac65b250a9c659f0a44ae240a35e04f0975d7d209015a6a08ff05a5085d631f0854b33408439c0e080d9ecc07f001d107c6736f07a8ecb807a8ba9d077c0398070a077a06d3d5a706702c4b062a64c9062261d5061fa5300605157705ec455c05adbcb6059368410562d82e0531292b052e909a04efe59204ef2229047e33be03b4ae7b039d8bc803490a2402f837d302c735ee02bd11b1029cf2ff0285c8da01f2ab5901dfd2d501d9bbc601c0a2e701701e9d016d22d90126197400fe0bba00e3454100bde8f600bd49f700a7538a006f467400173993
  | 7, 1 => 0x16ff47ca16db87d516d9da4616d5794f16d5435716aed34e161547e015e7beba153835661536f5a0152e3375152a4a5f1527cf5b1513d52b1475d86e146ac20b143cdd4213f3707213cdcef513b0aa69137d159a13525e1412b0971f12a87f78124f981e1247350612344f2212244500122291eb1218da5a120d0f3e118e29a2110d860010f75cf310f0ded710e836ae10e7060f10d0e74110cb88ff1092fa6510856c470ffd77280fd243600fd0eae90fc1bf1f0f951dac0f944e600f2360c70eda3acc0e3a65150e2c2b5b0e262e370dd76e550dcbec5d0daa57250d8014360d7abef60d69f8b30d3721ed0d2eb4f20d22bdcc0d1410b50cf472090cd582ae
  | 7, 2 => 0x23c3d3e623bd7fd6236221852346bf04231a64bb22cbbd57224692d0220049b521fc0c0b21b89a86218e6eda215c99cb210ec14920ae55402095c482200418631fd4b6831f83d1e61f6332001f5c86281f23ed1d1f111cbb1e7de7211e777df81e6a217b1e4bb9171e21ba521dff30a61d8ba0af1caf01861c9097a41c8d0fad1c71e4881c4774511c0f84c21bf9dfd31bcad3701bc4a2331bb5f8361bb491571b77b3c31b1bdf051acd78dd1aa030a61a1bdaef19f6988819edad7f196ff48c19574436193f4ae4193520121931313f18fa93691874ded018639dcd185335d218049f8417f731ec17c643f8179f56e0177f261c1776e90c175808f017496375
  | 7, 3 => 0x2e51cea52e2afef12e17c79a2dc2b55f2d9f33e42d94e5da2d8fa4172d4018832d3c4e342cf1b2a32cbc75032cb0f75e2c9b14692c76e7bc2c6000622c51623f2c4f87552bf8f9442be875e42b87e9732b2ee6b12a9d14172a974a332a79db8b2a01efe629ffda8d29c92c4f299da0842993a3d4293d672c291c117928e7344628727a44283e128928124cda27e586f32792ed33278a8ea8278a5c502773b8db277030e4276fbca3272a958826cf67d3268b5817265d7657261f058326041914260300c025fe02b425b09a1425a9658c259602d1258993a2255ab8c6252993fe24fefc2624dc2bde24dbb8c024b64aa324982c6f245a8f7724226c1b2409cb52
  | 7, 4 => 0x399419c33969f3d63926d0fb39170b0e390d6cb5390a1faa377e35a03757743e375409f437235dc33714f1c436e9b4de369a158a3674f554365aa9d43652973f362166ce3620580035d2ac5935d1fe11353cf9ff352a871634f5a8ff34ed7fbb34e5111d34b1ebf2347febe2346259883429b5c133e5cd2933d48892339b8194338ca333335a973e32f95b2332e4f5e4328d461d3278888632607e9c325fc724325632be3229cf8a3204fa4d31d1dc0f31cb1f32317615bf317487613160a5a630ea050630e2f8b830cc821c30be633530ba657c3084f21b307cf70f3065364c304d85d630166e862fce003c2fbed9f72f996bda2f3605002f01caf22ea2529b
  | 7, 5 => 0x48d96bda48d1af4748a6f855485d27a0470492d14692d7c6468b8dc1467018b64634331746250cd2461875a546168c2a45deb83b45d1dfad45553f88453a4809450872be446036eb4434ab2043dcc8b443bbe51b43a9c22542b7951a423080094207394041f812fb41d6f37d415ec5b040d2088b40cce3ab4062af31405830e33ff50f153fe06fdc3fd297383f8ec7693f61959f3ea6761b3ea5f0a53ea0d5ee3e9706b43e8a9b433e87bd2c3e4b1ee13e0eeced3e0c274e3e06d4c33da1925e3d53b7463d3953f53c5936f63c43c6dd3be0fc763b6018463b4f2ebc3b41eb9b3acbca7e3a6769953a2551873a1361173a12801f39db5d6439c351b3399a680e
  | 7, 6 => 0x53ba1c825392541d53877f18537ca56d5340ee3e52f5349d529eb8125256988052286dc151b27c0b5169e9d2514be8835127d968510786b550d842ac4fe2b4ad4fda814b4fbbe0534f9dc3754f9b58fd4f9ad1f84f794c924f6d14b64f3d0cc04f29e0d14ea8df604e944edb4e50438c4e2ccf5f4d9dd3c94d7ce0cc4d5727714d4045134d3320ad4d0eb2024d00fea84cc975b84cbfb1264c5c6bea4bf7bf074bdef1464bda97b44bb611254bb054c54b79f9ff4b5b394b4b4d97c54b49022a4b38e61c4b1d24574af6c6034ae764b14ad8304c4ad4bf8d4ac391134aa335514a80849f4a77870c49d14abc498de1cf4988038849489e2a493fe19848fb6fdc
  | 7, 7 => 0x5fc444005eeead255e91c3d35e8fe5905e2af37d5e240f755dd98a345d81b6995d0b8ef85cbea7345c8581a55c6f06355c2afb815c19f3645bffbba95bf9ce315beaa7ec5bd7019d5bd404c65bce6d9b5bca7e095bc1399a5bbb63e35b5bdba75af9d14a5ac05dc05abda2825ab41cee5a25d2055a18f8a059fde2ca59d13eaa59b2f5d3595a8fb558ff5b21587d3034585f81d55801c42a57b3b76857896fd0578360915780e5035760a7835758950456bd3f8856b3e7e056996fef56650c99562838e45627727b562077c35613d8ca5600458e55d9860c555b6abc5517ad0b54bedd225476faa35452cfc0544f6d305442c4755420b56653fb3a9c53f4d428
  | 7, 8 => 0x6c5f0b096c1996f76bdbbe3f6bb3172d6b828e3b6b71051d6acca3e36ab67ff26a9092d56a7398016a2a681b69d17f0b69cebe9e6992fa2469840b4f6974e50a697306c768f996fa6889e073686cbb42682b5ec4681828b067e21790679e92206770f194675cdf69673f4c28670e1cb866e2dce066cbbb6066ad9f4066a45ad1669d7bca6641906a6608295f66076d526602c52a65cb6ba365a07173655ad617653df4866526cf0a646f49c6642d229564131d2e63e0daa363686534632f3cb5630a18df62ccf2c4620cfb826201f7bd61b8fef3612176f4611354e861109d0b610723526101f15c60fb732f60c2b5c860b4ef9f60ad96c65fe2f2035fd8f5d7
  | 7, 9 => 0x7a33cbf2797c1875796f7775796ca7a079166a9a7900bbea78c7fc7178af36c178975718788830f17856e1017827639377f5cd54776d562d775bb929772dadb27713c9a176ff402276ec3a3b76963864768628ac76689af476584436765476527635c756760eb67b7609b9cf75b65fd37567283f74d11cd374818683744c28c073fad5ba73dba243737b8eb173405c56731551ac7300c12772e6cfca72562a0c721be5d971bb6861719afeef719899b97188c43a71809d01716ac3be7159e16370dab2b370abd6ca708c04e0706079156f8996a36f787f7d6f61bd9c6f4ed3d16ed9ebf36ec6e9996eabb4126e13b0096da1d0876d83f4d96cf2dada6cd6c860
  | 7, 10 => 0x85325e86852758b684623d67845f39ac845e76be84518e92842f35f48418d0d183b4ea1f83af0ef98303c5de82e974c6829bc4ac82649a208259ad8b8250c274823aeeab81e18a5581a401858141899c813b656d8114bdd580ffc97880d89b0680b06233809ab383809a223980980f6f807220478031dae5801ede117fbbfeb07fa386e27f7740317f6643967f570ff07f24c8b47f16c98d7eabcc7b7ea358697e36f1407e1641fe7deab6337dda7ac37d65015a7d475ee27d0d2faf7cf9946c7cd451587caee35a7c6316e47c4de4f57c23b9497b7c66037b71c0b17b3c6fc47b2d98fc7b205a2c7b1569587af6e92c7ad042277a7bde1f7a6cb7da7a5ba0b4
  | 7, 11 => 0x9374e84893749e7193646bf0929de29c91ef0dee91a5c6ba919a97cf91748ace90fe0fbe90e1406c90892e689063591e903084ac901c17b58f9cdb348f5a87fa8f4736618f212ce38f1e1dd48f0e14ce8ef38f198ee289038dcc95fd8da56d178da15e9c8d38fc838d33e3ab8d32f1478cd964bb8cbe77118bee0bd78bd8affb8bcf54e98bc33f108bafc4db8b8f72e68b4205528afb01f28abe55c88a6c67b38a5ac23f89a81592898eedb2898c180c8985c13e894eb3d18907695388e230d888d3e42b88917d3a882df267880948ff87e6404786a6bff68698f62586916997868e9052867a87588654e1e88645f255861c2e0f85fcbcd38597b3f0857d0f57
  | 7, 12 => 0x9ed032089e937c8b9e5b78069e5494c79e522e459e103f359dcef8f99dba3eba9d735a129d6c74449d693aad9d577f529d4cdf899d4c36309d1eedb49d16f8909cc20a7c9ca7fd439c8b4a339c7455d99c6c5b109c5450049c542b6c9c4501d19c1426b59be130f59b92527f9b75d31c9b69b2ca9b680f909b3bcf879b0e5f319aff38ec9ad50d409ac529a09abd2e659a63a1d99a53094c9a383f6a99ed0e1c99eba47299a96ef699890587994f0535993a63059939ddbc98ede31198c5d5839894b09197fff7a597a19848979656a29791c1349752cf47973c843f9672941d966ae86f96673857965daa899621f42295d7360a95ae6ec994f202d493dbdd18
  | 7, 13 => 0xabfe9dd5abbbaa1babb50135ab951a5aab739c09ab5b74a9aafa63baaaf3e85faa5056b2aa1d5a1ca9de97f6a9da3450a9cf8fa6a964a337a93de178a8b21a30a84c7657a7d3d57ba7ce4ed5a7c9bb1ca7beda6da7617d5ba75ba966a728b084a6d67604a6c3aad8a67bea5ba637c91aa628c0c7a5df2d46a5800250a56f79faa56db6dba5577d20a544fc09a543d05ca53e5d47a5131d6fa4dddfcfa4d3afe8a48c7509a454e127a41cfef3a30fcab5a2d128c4a284122ba20951b7a1bba7cca1996e1ba147638ea117e473a11191f4a0fb21b0a0d8e4b1a0c97d86a0ba5741a0b572eaa00816c69fa9bde39f73db939f473ef19ef5815a9ee8402f9ee33ce7
  | 7, 14 => 0xb9113bbdb9042b79b9012b50b8f1c043b8e1ccfeb8c18decb89f86c5b88be143b85cbcd7b8326cf4b7abe818b78e6097b777c4cfb70544a2b69bac16b678c9cab6783b91b5f12616b5e76f9bb5c738d6b5a4d64fb58526fbb561b2ceb55bb435b5582c3eb5371cfab51290e2b4d2b738b4c678f3b4374c41b3e5304db3e0c6e7b35b6a3bb34acaf8b2e6f780b2e488ceb2de4f3db2ab3aa7b2a1d77eb20a6775b1a6cc0fb1746ba4b12eba5eb0b93c27b0632387b03607c1b032b5edb026f193b01a02feb00e4f49afc067caafa095e0aef18a41ae8a98b4adf88a58adcaebecad673362ad0468fbac942925ac8c4250ac65e7a8ac52b293ac2a84c5ac0f5dc7
  | 7, 15 => 0xc952a32ec94813a0c8bce54ac8b17495c8677298c81f2730c7dde41ec7778c84c737093cc67ed741c65ac91bc639282cc6380503c603a7a0c56630fac55a2346c53386e3c506b13dc491dd22c47d4c9dc47709d4c45af3f8c412c2bac403b7dac403ad38c33fde0ec33e592bc2cd0c77c2b11c0dc2b02354c1816788c15ab574c132c639c11c134cc1062219c0684832c047c27ec044d405c03e47a5c03691f8bff9f808bff84702bfee87bcbfb5d86fbf7ad17dbf4c849dbe958af2bda6d551bd816734bced9093bcb9d0f1bc9c0c5fbbfe3380bb878fc6bb77a7e4bb34bab4bb3314debb1bc944baf17080bace1b3bba9aa7d2ba8ea619ba4cdd92ba28122b
  | 7, 16 => 0xd4a25d6ad496b3a4d43ee6d4d40d082cd409145fd3e17c61d39c51fed393ee78d34f0269d3407cefd2f411f7d2f06e18d2ca58bcd2b771aad2b03036d23315a7d227c0c0d202a09cd1b57e43d1a91410d14c61b5d108534dd0e2cf0cd0dc7e4fd0c93758d09f043ed07e8584d069b9cdd008803ed001ffc4cfe00e55cfa4cb5dcf7d6142ce85770ace4da72fcdf784aecdb1a3c1cd88a925cd726d92cd3d5fe9cc9ce5a2cc8bc1fbcc669e25cc63f5ddcc478247cc15e770cbfcd68ccbedf5bbcbe94350cbc0b069cb8678e9cb529d26cb214f4fcae3e5e9cab5d486ca9d48a3ca82e4d1ca78034cca413250ca3efc4eca3cff01ca2bc237c9e68fbfc978ac29
  | 7, 17 => 0xe243d4c0e20e9720e2052596e13c0a65e123dac1e10ba643e0c3e70de08e32fbdfe41a30dfcc4edcdfc005fcdf6f9a27df5a293cdf2ab0c3df293675dedfcd84de97e035de8d753ade770fafdd9a92e1dd777b33dd3d3700dc8733d7dc3ecb7bdc2f9540dc16dd87db8b9fa6db80ec10db6ae912db640746db57c61adb2d59dedb126aabdafe5c63dae8fa02dade628fdac79d07dab07220da9b2f8cda706628da584788da208f12d9541a87d9540efed8c02ba6d8ab8c6dd86c86d8d860e58bd8083958d7c9d0fdd7c0e84fd7b762f6d79fc674d739dc77d7227789d6f99acdd654ba97d58069dad57f5945d5723b89d52267b9d5221d85d4f9c91cd4a27a0d
  | 7, 18 => 0xecfba301ece846cdecd6a87fec93cc24ec84cd3dec5198b6ec3446d8ec1a55b1ec18f9fbec0c0acfebbf6fd7eb935a2deb7388ebeb5b6847eb502601eaf38a52ead661aceac73b67eab87239eaa74662ea5ac554ea0dd1fae9d2a346e9a35f3de95de944e9166dc4e9000c28e8a59ddce875cb50e85a06bfe857d366e840a3c7e835be74e7e545a2e7d97a98e7cf96f2e7a703b6e776c717e759c3afe753c180e6e25abfe6d02b6de6b13fbde6904ae3e668c321e604cd1ce5eb0704e5e3c7f5e5d9d306e5d83bd8e5d309aae5c79adee5939357e54b256de500e72fe4fdb768e4b06ecde42b15fce4205b86e3e840e8e2d72b5fe2a40986e24d3f82e2443485
  | 7, 19 => 0xf96935f7f9387697f92eead1f905cab7f8e60afef8b10098f85763bff7db01daf7c4f1aef78595cbf76914c4f75ce064f75b0221f7361cbcf6be1b59f6767b64f642f83df5e99d22f5c329f8f5c085b6f5a8419df5603df3f4f61812f4e6690cf4cd8230f4cad83af4959a9af4920bdcf48c562bf3f98efbf3e928d1f306711df2c866d9f2b2b829f28a24edf2426102f236e2b7f22a66b7f1f919cef1e4bf45f1d41850f116c312f0bb5d0ff0b3f493f0af8180f05a6807f042d506f02e46a4effe0a6fef5f6388ef2bee39ef241b62eee42dfdee9f484bee99326fee5c41c7ee587d50ee573222ee4424d3ed853575ed7f06a7ed5c2079ed44dcb7ed10be9e
  | 7, 20 => 0xffef333fffed5e5cffdf9f6affd52eb8ffa51c9eff7515ceff68985bff5e4a71ff3d0c90fe9888c1fe5521f7fde618fefdcf3e09fdc0814afdb3b671fdacc1effd3b8b21fd0dbf9cfce43c25fce35238fc792c06fc26e643fb762a92fb70e3a1fb48ea22fb3647f0fb15e084fb10c087f9ff19d6f9deadd5f9a9375ef9a492cf
  | 8, 0 => 0x12afea60121250461203cd3d12034bf411aa665d11984aaf1134d98b1133706110fb98ac100673930fd78a7a0fc3b1df0f5b4b4d0f5790440f3fa5900f3ad1d20f2555520f0eb80d0e0815b50dc84fe20d82bce40d7d6c860c773f860c61d3620c5d09e50c0d30c80bfe0a830b15f2c70a39349c09de22d109cffd8209362f25092d7b59091c8009090539cd08f35af2089092cb07db97c807c4f17b074f5184072f7f9a072b4421069910f8068a0226060e483705dedabf04d9263804c0635404782a160455b23903b7b6530335e21d030285c3029f3d03025d084f02364b0c02073845012c952501203cb5011ae94c00e490f200e34df100ddf2a300672439
  | 8, 1 => 0x2946da2728d33cda281f543527dc96a02770017727335ae826e82b01254a64ef25050bbd242898c82406283b23d66c0123d4433c23c8f7f1237cdf7523771c9922e947292272cfa3224ab5592192b39b213adaef20fe59dd20d53b2f209f6777207f55312073dbac1f6c42e51f3737ef1f233dd11f1de2f31e4a28f41e1f0c7f1dedaf2f1de9b2d51d6cc1251cf51ab41cca14431cb620801c726da01c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81afe2ed51aea0a4d1ab270b81a8a871e1a80a4a91a0a9047194af0fa19056fde182316f117e236e6179e92531795e897165c071914d87607145fd9fd143b447a13b9b29913741cbf133beb481306919e
  | 8, 2 => 0x3bef7fd43b7a38d33b772aa23b6203c23ac240543a93fdb63a4ff2593a3de66b3958a0f339278ce538e13390386f3fd6378e462f375cae6737599ab236b8da2f36a4a3bc3674907336650291360eea8235758c3a351a71ab34f2412834b61b21346eef69342fa7293415ef49340a2dc333c66001330fd5ca32f7a62632d3b4783271372f31f62cad31cf51d531cd2cc2316461b03157935130290db42ecb0af82eada9342e8161812e5ad0f42e4d59812de250752dbc729b2d9c2f0a2d4e2c012d3767d92d0125432c76797b2c75d4d22c07c3d52b6edaf12b6276682b61d0852a7f57d22a709c152a4383fa2a03bd0c29cf964b29c14690298a64c9294fefd2
  | 8, 3 => 0x52c74340529774c25288adbf528778155259d3f65214412e51e8ca485193eedc5169f3c25146eedb4f47666b4ea4dd984d654bd94d60ad1d4d54562f4d4d1ae64d1f0d0a4d0926484c197ce34b8bd0864b1a6c94498803884979bcf248f2133348729a87485d3356484a46c948262bfc479eb2bf47311ff74729fcca4719203d46710d20455186bb44fac76444bce07c44a1f9124464ac9d440aae1c43ef3faf43a7e3b543007ac442a966054210a9cf416b83fa40fbaa51404f1c0b4004bb263ff68f7c3fb6052e3f96d4a93ef803273e95daab3e8e344a3db6d5af3d79f0be3d6725923d4653de3d421e443cecc7523c82caf53c72e43a3c5548163c1a0eb1
  | 8, 4 => 0x637cf86f62fdb38362e4a82462e1516562df2e22623d59bb61f6fab761ef8f4561cbcfb861c4ca0961ba2ea661acaf4061aab76f619d587e6182ff0961705634611f4c9560e2837260de9ed760b4fdac60800df6606bdc575ffebdc45faa0f485f42f66a5f0aed525f0070025efc72495e76f40d5dfdfb1f5df356535d9313835d7a95f95d2251fb5d17cb925cd9d4965c09abb45b9300ff5b642e405ad63cb15ab1743c5aa50f235a718fc25a3189ca59d44cdb58d9d417586cdc5d5843cc14582c6ced57fe302e5709eed656f6dacc56d70d6f56bc14ea5628883b55b0691a54faa4b654e7127f54b439e854acda40548865cf547a381d53a138d552d9dbb3
  | 8, 5 => 0x77cb5356775fe21d76f5200b76c6f065769239d87656ba3b75835276757c98e975799391751a8a697506df3b7432ac4a740d023d73f5bfea739aba4d72973ea3723112c2722f1a60716e180b70c409cc706ee5426ffb47d66ff842d26fe334a96fdeeb236f7703606efb5b9c6ecbe70b6e6463096e6019a66ddf9bf86dbc6b376d097f346ce1db266c6fb5386c53776b6c3fb0cc6c3b3fd86c2af9786bdfc9916aad1ab56a37693269f7689d6990f250696c7d4d6905f1de687be4eb686b79bd6820446d67fd978d67226952670c27f966a83bea668492776673a3f3661c891c65c297b665b7cff065ac0cb8657e3cb1653f8376650d018564fe0ced63e0daa3
  | 8, 6 => 0x8af104c38ac9c9408a31c0758a2c30a9897f98c8887d9a7e87eccaff87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca85618e7785096e7584cb225e84c7ef06848e7339847427a684515c628429fe2383a7510f838f1173835820f58335bccb8326c83f82bdd06b82af41db82912c538245fc6c81a96b4a81825f168166b812813494a080f8674380761e008065600a8059a252800163fe7fd0a08c7f4e6f717f3218677f19460a7e66cd0b7e64327c7e439ce07e22d36f7e1a41d17e1902957df89e587cd1c3137c6b15987c5139427ba151157b34b1e67b0689127aa961167a915ed17a73dcc57a4a86af79e4cdcf79478440789c2ad678684b4e
  | 8, 7 => 0xa0996627a08a9f8fa02f27be9f665d639ed6f20d9ea809f79e937c8b9e7fde839e6b37349e2ebeaa9ddc40279d99e6009d74f3089d5b9bb69d4346a79c975c789c2db8489b27299199f3538199ef25fd99e605dd9980045f99601a5b99563c299953801d98cdf0cd988a940b9856c76d973ed5bb971d1063971576b396d0746a96bfd52d9676bde995f6170295dafd7595b644f095a5e4029575775e9510fdda9501a0859462b9ff936e5d7d92b76c1d9292db56924c0e4492271bc391b43b4190bff9e9904481bd8fd5b8278f7b7f1a8f0d1f5a8e8a72468e6174548d9263128d8d8c8c8d6196138d4cfa1f8cf9d90f8cac0e998ca08ee28c39ef2c8bf9ac1f
  | 8, 8 => 0xb873dd03b7687b7fb6d8d75bb6b9fdb8b68da774b6074455b5f3d32ab54ee1f2b4bc9425b3a73663b38388a0b359fd8cb288bb04b270e6dfb1c7f7b8b1c03c6db1b9b89cb1835a13b07cfb78af18598aaed3962eaec60e88ae42d19aada2c284ad8f2f48ad5b52d7ad2b887fac905a35ac857047ac0707d9ac03c689abd6dc81abd1ae2fab8343f3ab24231eaaab0016aa8f5ebaaa57ed2ba9dcb0daa8b166afa8a06769a8836763a87d0737a854886da7d6ccb2a7b45779a787170ba7451c10a6c36e48a641cd3da637c91aa6233895a5e1048ba595d4a4a4c972f6a44f8f04a443ceb6a4219285a3bc95ada2ac0e11a2856c09a250b03aa1f93924a1b7ccb9
  | 8, 9 => 0xcacc134fcaada87dca6f605dc9a9074bc9723d2ac93813c2c8f9ad78c8df9adec88e04d1c871ab81c7b2b977c74fc98cc712a95cc6ff1725c6961c3bc665ab70c5d12534c5b466f5c5abd77cc57e8c6bc541960cc401c7bcc3fbbc62c3c94e1ec3b2d527c35c2706c33e8f23c31a71ffc28895cfc2838668c2054b3fc1c961a3c1a17268c174ce48c1666d39c1162fb5bffa6377bf932072bf344d4bbf203be4bf043721beaa9bedbe46a967be447e4cbda79e73bcfc50b1bca76cc7bc493651bc2f8825bc1bf5eebbfe3380bbec2fc5bbe65413bb73ec4ebac7e909ba5dd02cba0fad65b9b6b765b9a9397fb94a71c2b91526ddb8d96746b89f86c5b893fc46
  | 8, 10 => 0xdd4e61d9dd2676c2dcae7700dc6d9039dbe4cf51dba8f6f6db22e5a3da67937eda40aaa2da3e4308d9ce1a0cd980a4dad965f631d8a178c2d85ec19bd76b586dd744e4e4d7202886d70629ebd702bf77d6d9413cd6324223d6069045d58cc4afd5785759d56e1b5dd553ab03d4555e61d3dcceafd3c2bc15d3360f72d3261dd9d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d220727dd20732cdd1f2a976d18f0176d14d2c02d12c9509d0c5d5bfd0a04b2cd08ef8b3cf3c511ccf2bfc21cee4c0d7ce88a557ce21b05acdfdc547cdf784aecd75390eccf7257bccf611f9ccb1442eccaea0ebcc498e70cbf8a2e1cb9ed109cb0bf4d2cb078035caff024acaea6e3d
  | 8, 11 => 0xf2721ab8f1c13b9ff1714c2bf1585dc2f1551f9cf110d2ecf0fd7c3cf0cb414af0c94cbff07ed1b1efced22eefa22a00ef86a911ef463ff4ef20aaeeee43f5cfedaebc5ded4cb68cecdca221ec628b55ec49cb77eb9a0147eb629153eb387d72ea52f08fe9c11186e9b49d18e98d012ee90c618ae8b74285e8083267e7ab016fe79942e3e7919837e7484ecae6c9add1e6c5ad87e6b6c017e682d354e5b9d19ce59bb07ae591dc4ae548998ee4f1973be4491768e42de242e3c899bae2b31bb3e2a438f4e2699555e1b418c1e18cd7c5e17f6a1ee11b01c6e0ad28e6e079795be052c65fe02ff8c6dffc3c88dfdc66f4df752a01df3041e7de2301cdddcd5c28
  | 8, 12 => 0xffa59132ff4ee851ff42f187ff1600c5ff11ddb5fe4a5a22fe02d276fdae81a5fcfd74c7fcd07d12fc481500fc278b8cfbd7cab9fb7f6cb6fad91c3efa8ae9a3fa551912fa3b72c5f98187cef891dd94f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4e5aef1f4d53b27f4c26ffbf42ebc7ef3f7ad9df3e99500f39a63bcf29d48ebf28e22a6f284aa95
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa422725b09a141acd78dd15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x310dc264144000000000084101874c8050c4400
  | 6, 0 => 0x84101001cc464813000000000108105000000000000300000001081050009d050c4300000000000000200000000000020000000000003000c4620d5300000c4620d530000000000000030000065101204001d460509300001c8354c430000000001081050000000000002001cc60509300001d4404123000000000000003000000008410100000001081050008436085300000c8310c030000000000000030000000000002001c446481300000d831081300001c446481300000000000000300000000000020000000108105
  | 6, 1 => 0xd831081300000c8050c43000019565101300001c446481300000c4460d53000000000000003000d831081300001c44648130000000000000020019431101300000000000000200000000000020000000000002000000000000200000000000010018c31101300001d446481300000c8311093000000000084101001cc46481300001d446481300000006510120400012320c4300001cc46481300001d446481300000000000000300000000000020000000084101001c46050930000095650813000000000000003000dc61508300
  | 6, 2 => 0x1e264143000009d0500e3000000065101204000c8324c43000009d05006300000c4620d530000000000000020000000108105000c432002300000c4620d530000000000000020000000000002000dc6150830000000001081050000000000001000dc61508300000000000000000101320c4300001d44040a3000001a320c43000000000000002000000000000100000000000030000000000003001d5320c43000000000000003000dc2641430000000000000020009905814300000d831081300001c44648130000099320c4300
  | 6, 3 => 0x3001d44040e300000c831040300001d440406300001d9320143000009d0510930000000000000030009d6510130000016320c4300000c4460d5300000c4460d530000000000841010001226414300001c4324c8300001d446481300001d446481300000c4460d5300001cc4648130000000000000010000000000003001cc464813000000065101204001d44051530000000000000030018c311013000018c3210130000180320c430000188310c53000018c31101300
  | 7, 0 => 0x3101220000000354c42000000000000000000003240620000000000000020000046481200000000000000200000000c410400000320c4200000006050820000000255012000000000000000000006110120000000000000010000065101200000000000000300000604c8200000000000000000000054812000000000000004000004540a20000000000000010000000000005000000640e200000003000a2000000000000004000001545420000000605042000000000101104000000000000200000008062000000000101104
  | 7, 1 => 0x5806200000000640e200000000000a10400000058c0200000006050420000000048812000000000806200000003240e20000000000000000000000000003000000000000000000154c020000000404122000000003806200000000000000200000000000020000000000003000000000000100000048c020000000464142000000000000004000000001610400000354c420000000000000020000000000003000000000610400000464c020000000000000020000021085200000000080e2000000000000001000000540a200
  | 7, 2 => 0x80e20000000311092000000000000005000003101220000000000000020000000000003000000000000100000000000030000032012200000000001610000000320c420000000000000040000000000002000000480a20000000000000030000031002200000000000000300000000000030000061101200000000000000300000000000010000000000002000006510120000000604c820000000310122000000000000002000000000e10400000000000040000000000003000000640620000000000000050000000000002
  | 7, 3 => 0x1610400000000000020000000000000000000280620000000000000010000000000005000000010110400000000000010000000000002000004250120000000058142000000000000001000004041220000000000000060000046481200000000000000100000068812000000000000003000000000000200000000000050000000000003000006041620000000000000050000020406200000000000000100000464812000000000000004000000000000200000000000020000065012200000000580e2000000000000002
  | 7, 4 => 0x500000604842000000035414200000000000000200000000000010000000000003000000508520000000600c42000000032109200000001640e200000000000000000000000000020000065081200000000000000100000425082000000000000002000000000000100000069012000000000006104000000000000200000000000020000000000003000000388120000000000000030000026414200000000640620000000000000000000005915200000000000000000000610c120000000601152000000000000005
  | 7, 5 => 0x4000000000000400000000000040000003881200000000000000200000000000030000000108105000000000000400000000161040000002806200000000000a104000003108120000000001081050000045115200000000000000200000000000050000000000002000000000000500000320c4200000006110d2000000000101104000000000000100000000000000000000000005000000000000500000254022000000000000003000000000000200000204062000000000000003000000380a20000000610d5200
  | 7, 6 => 0x2000000000000400000000000020000000000003000000010110400000000000040000000006104000000380a20000000610d52000000000000002000006048420000000000000040000000000002000000000000300000000c41040000045115200000000000000200000000000030000000000000000000000000200000610d5200000003100a2000000004816200000004544020000000650812000000020406200000000480220000000415042000000065101200000006310120000000069012000000000000005
  | 7, 7 => 0x4000000000000200000600552000000000000004000000000000200000000000020000000000001000000000000200000000000000000000000002000000000000300000000000030000005806200000000000000200000000000020000000812200000006508120000000000c4104000000001210400000000000030000015406200000000000a1040000003881200000000000000300000060122000000032412200000004040a20000000000000050000000000002000000000000400000000000020000004806200
  | 7, 8 => 0x100000000000020000000000005000000484020000000000000020000000000005000000000000000000324c8200000000580e20000000000000040000016002200000000009010500000600852000000036081200000002641420000000050c4200000000385520000000000000050000000000000000000480220000000000000040000025481200000001640e200000000000a1000000000000003000000000000000000009092000000004802200000004150420000000354d42000000000000003000000480e200
  | 7, 9 => 0x5000000000a1000000000000004000000000000200000000000060000000000002000000580620000000000000040000000016104000000000000200000048812000000000000004000002641420000000000000050000000000003000000000000300000454c020000000264c42000000000000002000000008410100000000000010000000000005000000000000300000000000020000006012200000002540a200000000000e10400000000000010000000000001000000000000400000000000030000060416200
  | 7, 10 => 0x310c52000000003840200000000010810500000404162000000000000003000000000000100000000c41040000000000003000000000000200000204122000000000000000000006310520000000365142000000000000002000000000000000000000121040000000000004000000580e200000003608120000000050c42000000032014200000001640e2000000031016200000000480a200000000000000500000000000030000010006200000000000000400000460d5200000000649420000000000000020000000000004
  | 7, 11 => 0x310402000000000016104000000000000300000000000010000000006104000000010810500000000000020000035501200000004240a200000000480a2000000000000003000004048520000000650812000000000000005000000000000500000000000040000010006200000000080a200000000000000300000048c020000000000000040000036081200000000281220000000354c42000000042481200000000488120000000310852000000000000003000000000000300000000c410400000000161040000000000002
  | 7, 12 => 0x30000000000003000000000000200000425082000000000000005000000000e1040000000000002000000000000300000001081050000000000003000002641420000000000000010000000000001000003108120000000000000030000000000001000000000000200000300062000000000000002000000000000200000310c5200000000000a10400000038402000000065101200000000640e200000000589520000000000000050000000000005000000600a200000000488120000000000000020000000000006
  | 7, 13 => 0x5000000000000500000000000000000000000005000000640e200000000000a1040000000000003000000000000300000068c4200000000000000000000000c410400000605092000000026514200000000481620000000038c020000000001011040000061508200000000000000500000000c4104000000485520000000404812000000000000000000000000000600000000000020000000000000000000000000200000250062000000006406200000003110c2000000036002200000000000000300000600d5200
  | 7, 14 => 0x20000000000003000000000000400000058122000000000000001000002544020000000000000030000000000002000000000000200000000000020000061081200000000000000600000000000030000045406200000002040a2000000000000003000002644020000000064062000000000000003000000000610400000300062000000025481200000003241420000000614812000000000000002000000000000500000000000030000003894200000000500620000000654c820000000000000020000000000004
  | 7, 15 => 0x4000000600a200000000484020000000360852000000000000003000000640e2000000000000002000000000000200000068c4200000000000000200000000000020000003915200000006050c200000000500620000000610c9200000004241620000000058122000000000000000000000000000200000000000050000016514200000003110120000000038c0200000000000a1040000005406200000002640e200000006150820000000000c410400000008162000000000000005000000500e20000000310c0200
  | 7, 16 => 0x500a20000000321012000000000000002000001001220000000000000020000000000005000000000000200000000000020000000000003000000000000300000048062000000000000002000006510120000000000000000000006514200000000000000300000604162000000000000004000002640e20000000320c420000000000000020000000016100000000000000100000000061040000035402200000000000000200000000000030000000000005000000540e200000000088520000000000000020000000000002
  | 7, 17 => 0x5881200000000000000300000000000020000060508200000000649420000000000121040000000000003000000000000200000001011040000000000000000000480e20000000324c82000000000000002000000000000200000424402000000004840200000003608520000000254c0200000000000000400000000000050000000000002000001545420000000000000020000000000002000000000000000000000000030000036085200000006050c20000000610c9200000000000e10400000165142000000031101200
  | 7, 18 => 0x2000000000000500000264c020000000354812000000000012104000000489420000000204852000000000000005000000000000500000000000050000000000002000000000000200000000c4100000000500a200000000380620000000000c410000000000841010000000000003000000580a200000000000000300000048c02000000046414200000000000000100000000000030000000000005000000000000000000000000030000000000002000000000000300000654c420000000000000010000000000004
  | 7, 19 => 0x3000004648120000000000000050000000000001000000000000500000000000050000000000001000000501220000000000000030000021085200000000000000300000000000020000065002200000003540a20000000600c920000000000000020000002885200000003001220000000000000020000060508200000000000000300000000061040000031002200000002108520000000000000030000000000002000000000a10400000000000050000000000002000000000000500000000000020000065501200
  | 7, 20 => 0x300000000061040000004815200000000000000300000320c4200000000000000000000610c120000000404062000000000000002000001000a2000000000000003000000000000300000000c410400000620d520000000000000030000000000001000000000a104000000000000300000058142000000003806200000000000e10400000324c4200000000688120000000000000040000000101104000004541220000000001011040000005055200000003600620000000424c020000000048c02000000046414200
  | 7, 21 => 0xe104000000000000300000000000020000046481200000004040e20000000620d52000000000012100000000000000000000000000020000000000003000000000000200000600c4200000000000000000000000000030000000000003000001640e20000000068c42000000026440200000000000000500000000000020000031002200000000000000400000001081000000032002200000004350c20000000265042000000000000001000002040a2000000046440200000000000000000000038c42000000032501200
  | 7, 22 => 0x1610400000000000010000046481200000006310120000000000000040000000000004000000000000200000000000040000000000002000000000000400000610c12000000025406200000000000000000000000000030000000000002000000008410100000000000010000031081200000000000000400000000000050000000006104000000000a1040000000000001000006110d200000000000a104000000000000400000068812000000000000005000000000000500000324c820000000000000060000000012104
  | 7, 23 => 0x2000003108120000000000000020000000000005000000000000500000000000060000000000003000006110d200000004040a2000000000012104000000000000200000000000050000000000002000000480620000000000000000000000000003000002540e200000000000000200000000c4104000003000a2000000000000005000000000000300000600c42000000006881200000000000e1040000045115200000001640e20000000058d52000000005885200000003100a20000000000000030000000000000
  | 7, 24 => 0x480620000000000121040000031081200000003544020000000100852000000032402200000000640e200000003600a200000000000e104000000000000300000605042000000000000003000000080620000000160022000000000000005000000000000200000320c42000000000000003000003100a20000000000000030000001812200000000000a10400000000c4104000006310120000000354d4200000000000000500000058812000000000084101000000480e20000000354c420000000464c02000000005840200
  | 7, 25 => 0x310122000000000000004000000000000200000610c920000000000000030000000000003000002641420000000320c420000000000c410400000000841010000000000004000000000000200000038122000000000000002000000000a104000000000000300000000000030000025494200000000000000100000000000020000000016104000000640e200000000001610400000000000020000061101200000004040a20000000651012000000000000005000000000000200000604c820000000000000020000042406200
  | 7, 26 => 0x400000404552000000000000006000003651420000000000000050000000000002000000000000500000058c020000000000000020000000000002000001600220000000404122000000000000002000003101620000000000000020000000000005000000008410100000460d52000000031055200000000480220000000000841010000000000000000004240e200000000480e20000000000000040000000000002000000000000200000354d42000000000000001000000080e20000000000000040000065481200
  | 7, 27 => 0x200000354c0200000000080a200000002040620000000300852000000000000002000000010810500000460d520000000254942000000000000002000000000000100000000000010000000000002000000000000200000264142000000000000000000000000000000000000000020000000000002000000000000300000000000020000000000003000000010110400000000000030000040416200000000511520000000060122000000000000004000000640620000000631052000000000000003
  | 7, 28 => 0x200000000000040000065081200000000000000300000000121040000000000000000000000a1040000006901200000000590120000000000c41040000003881200000003240a20000000631052000000000006104000000000000200000365142000000000000002000003104020000000000000020000002806200000000000000200000000000020000004895200000000000000500000058c42000000032016200000002640e20000000324812000000000000005000000001210400000460d5200000000000a104
  | 7, 29 => 0x6540e20000000000000040000000000002000000000000100000001011040000000000002000000000000400000000000040000026514200000000000000200000000000020000000000001000000580a20000000651012040000000000002000000000e104000000080a200000000000e1040000000000005000000000000000000000000010000006406200000003110c200000000380a20000000610d52000000000000003000006048420000000360022000000000000005000000501220000000001081050000000000000
  | 7, 30 => 0x500e200000000000000000000310c0200000000640620000000324c8200000003110c20000000000000050000000000004000000000000100000000c4104000000085520000000360022000000042412200000000000000200000610812000000004802200000004150420000000000c410400000000000020000000012104000000001210000000000000050000005006200000000000000500000000000050000000000002000003104020000000000000030000000000002000003204020000000000000060000000000004
  | 7, 31 => 0x2000001640e2000000040494200000002040a20000000000161040000000000006000000000000200000000000050000000101104000003241620000000050062000000000000002000000000000600000000000010000005806200000000000000500000000161000000000000002000000000000200000310942000000000000005000000000a104000000000000400000000000040000000000002000002651420000000000000010000006012200000000000000300000264c020000000000000040000000816200
  | 7, 32 => 0x3000000000000300000000000050000000000004000000000000200000000000020000000000002000000580a20000000311152000000000000003000006041620000000000000020000035406200000000500e20000000000c4104000002140620000000310c0200000000000000400000320c02000000000108105000000580e2000000000006104000002650420000000065142000000000000004000000011410000000360812000000060416200000000000000500000050c420000000000000020000061081200
  | 7, 33 => 0xc410400000000000010000000000003000000480a2000000032440200000000000000500000000000030000005881200000000000000500000000000010000000000004000001000620000000000000020000006494200000000000a1040000000084101000001548120000000038d52000000000000002000000388520000000000000030000000000002000003101520000000405152000000061081200000000000e10400000000c410400000000000010000015454200000002040a20000000048812000000000000002
  | 7, 34 => 0x4000000000000200000425082000000000000002000000584020000000264c020000000000000010000000000001000003101220000000000161040000005095200000000000000200000310c520000000038402000000000000002000006250120000000000000030000000000004000000580a200000000000000300000254942000000000000001000000000000200000000c4104000001540a2000000006514200000000000000600000204062000000040415200000006041620000000000000040000000012104
  | 7, 35 => 0x200000000000030000036006200000000000e104000000000e104000000000000500000000000040000000000005000000501220000000000000040000000000005000000000a10000000000000010000065002200000000000000200000000000050000040412200000000001210000000058812000000006494200000000000000500000000000050000000000002000000000000400000000000000000000000005000000000000300000000061040000000000002000000000000400000000000010000003881200
  | 7, 36 => 0x4000004350c2000000000000003000002650420000000464402000000000000003000000501220000000038c4200000000000000400000000000040000000101104000000000000300000000000050000000000005000000000000200000068c420000000000000020000040406200000000000a100000000588120000000264c0200000001000a20000000324c0200000000000000200000000000020000000006104000000000000300000300062000000000000002000000580a20000000000000040000000000003
  | 7, 37 => 0x50000036006200000000600a2000000026012200000000000000100000000c4104000000000000400000058552000000032006200000000640e2000000000000004000004040e20000000009152000000000000004000000000000200000068c4200000000510920000000050122000000000000000000000000000200000000000050000065002200000000481620000000038c020000000000000030000026440200000000000000300000615082000000000016104000000000000500000000000010000000000002
  | 7, 38 => 0x4350c20000000265042000000046440200000000000000200000038c4200000000000a10400000000000020000000000002000003200e200000002651420000000404062000000035412200000000000a10400000048852000000036481200000001000a200000000000000300000620d520000000000000030000000108105000000000000200000000000010000000000001000000000000200000000000010000000000005000000000000200000620d52000000000000002000000000000500000001081050000000000005
  | 7, 39 => 0x30000000000002000000480220000000000000020000000000005000000000e104000000000000500000000000020000000016100000000000000300000000841010000004840200000003608520000000000000060000000000003000004040e200000003000a200000000000000500000650812000000000000006000000000000200000000c4104000006050c2000000000000002000000000000200000610c9200000001651420000000000841010000031101200000002644020000000000000020000000000001
  | 7, 40 => 0x200000000121040000000016104000000001210400000000000040000031095200000000500a2000000000000004000000000000300000000000020000006012200000000000000400000000c410400000000000050000000000000000004548120000000600952000000000000004000000000000500000354c4200000000000000300000464c02000000000000004000000000000200000000000040000000000004000000000000200000058402000000000000002000000488120000000000000030000015440200
  | 8, 0 => 0x1041000000000101100000000000000500000000000040000000000000000000000000200000000000040000000000004000000000a1000000000000003000000000e104000000000a100000000001410000000000000020000000000000000000000000200000000c5100000000000000500000000000020000000000003000000008110000000000021000000000081100000000000000000000000121000000000000002000000000000500000000121000000000000004000000000000400000000061040000000101100
  | 8, 1 => 0x10c1000000000000003000000000000200000000c9100000000000a100000000000000200000000161000000000000000000000000000100000000121000000000101100000000000000400000000c51000000000000002000000000000000000000000040000000000002000000000e104000000000000200000000c0100000000000000200000000811000000000016104000000000000400000000851000000000000000000000001210000000000000050000000002100000000008410000000000401000000000000005
  | 8, 2 => 0x200000000141000000000000003000000001610000000000000040000000000002000000008110000000000161000000000101100000000000000300000000c110000000000000020000000002100000000000000400000000000020000000000003000000000000500000000c41000000000000001000000000a100000000000000300000000c41000000000000003000000000000000000000000050000000081100000000000000500000000000050000000000003000000001610000000000411000000000014100
  | 8, 3 => 0x200000000d4100000000000000400000000000050000000016100000000001410000000000000020000000012104000000009510000000000000030000000006104000000000000000000000c91000000000000001000000000000000000000000020000000000001000000000000400000000151000000000081100000000001510000000000401000000000000003000000000a10000000000541000000000114100000000000000500000000000040000000000001000000000000500000001011000000000041100
  | 8, 4 => 0x10110000000000c010000000000c41040000000000004000000000a100000000000000100000000000020000000016100000000000000400000000d4100000000000610000000000021000000000000003000000000000400000000551000000000000005000000008110000000000000000000000014100000000008110000000000c81000000000000001000000005410000000000000030000000040100000000001210400000000151000000000000003000000010c100000000000e10400000000000040000000000005
  | 8, 5 => 0x3000000000000200000000c010000000000141000000000081100000000000610400000000000050000000000005000000000000100000000c410000000000021000000000000004000000000000000000000000040000000014100000000000210000000000000040000000000004000000001610000000000000040000000000004000000004010000000000000050000000000002000000000000200000000c4104000000000e1000000000000003000000008110000000000000040000000000004000000010d100
  | 8, 6 => 0x200000000000020000000000004000000000e100000000000000300000000c4100000000004010000000000c810000000000000020000000000004000000010910000000001051000000000006100000000000e1040000000000005000000000000500000000000030000000000002000000000000400000000000020000000000003000000010d100000000000000400000001011000000000000000000000000a10000000000000000000000000001000000000000500000000401000000000000001
  | 8, 7 => 0x1210000000000c41000000000006100000000009510000000000000050000000016100000000000e10000000001011000000000000002000000000e104000000000a10000000000000020000000000005000000000000500000000c410000000000c0100000000000a100000000000000200000000411000000000006104000000008110000000000000040000000000004000000008110000000000121040000000000003000000010110000000000000030000000012100000000001610000000000161000000000006100
  | 8, 8 => 0xc4100000000000000000000000c81000000000000005000000000610000000001011040000000006100000000000000500000000000010000000000001000000000000400000000d5100000000000000200000000000010000000002100000000000e10000000000000040000000002100000000000000300000000000020000000101100000000000000300000000000050000000000003000000010810000000000c0100000000004010000000000000010000000000004000000000a1040000000000004000000000a100
  | 8, 9 => 0x6100000000000000400000000161000000000002100000000000000400000000c8100000000000000500000000000010000000000002000000000e100000000010110000000000000040000000085100000000000000500000000c41000000000115100000000000e1000000000000004000000010d1000000000000004000000000000400000000000040000000000005000000000000200000001041000000000000004000000001210400000000000040000000055100000000000000100000001011040000000000004
  | 8, 10 => 0x101104000000000000100000000c41000000000115100000000000e10000000000000020000000002100000000000000200000000c5100000000008110000000000000050000000114100000000000a104000000000000500000000000040000000000002000000000000400000000000020000000000005000000000a10400000000000030000000006100000000000000400000000000010000000101100000000000000200000000c010000000000000010000000000004000000001610000000000000040000000000000
  | 8, 11 => 0x40000000000001000000001210000000000c41040000000000000000000000000300000000000040000000000002000000000610000000000811000000000000001000000000000300000000941000000000000000000000000e100000000004010000000000c410000000000000040000000002100000000000000400000000401000000000000005000000001210400000000000020000000000004000000000000500000000000030000000000005000000000a100000000000610000000000061000000000000004
  | 8, 12 => 0xc01000000000000001000000000e1000000000012100000000000000400000000021000000000000004000000001210000000000000050000000016104000000000000400000000841000000000081100000000005510000000000141000000000000004000000000000100000000000040000000016104000000008110000000000021000000000000002000000000e100000000000000400000000000020000000016100000000000000200000000c9100000000010c100000000000a10000000000161000000000000005
  | 8, 13 => 0x1210000000000c410000000000000030000000081100000000001510000000000000030000000000002000000000a1000000000000000000000000210000000000d510000000001091000000000006100000000000000100000000000020000000000002000000010c1000000000000002000000000000400000000000040000000016100000000008110000000000c010000000000c410400000000000030000000012100000000000000000000000c1100000000000a100000000000000100000000000010000000094100
  | 8, 14 => 0xa10000000000000040000000000001000000008110000000000d41000000000000000000000000000100000000c0100000000000000400000000151000000000094100000000000a1000000000081100000000001210000000000000020000000040100000000000000300000000161000000000000005000000000000500000000161000000000081100000000000000400000000c1100000000010110000000000000040000000000004000000000a100000000000000100000000000050000000095100000000000e100
  | 8, 15 => 0xd4100000000010110400000000000020000000000002000000000000200000000000000000000000004000000000000300000000000020000000000004000000005410000000000161000000000000005000000000000300000000c5100000000004010000000000000000000000000003000000009510000000000c4104000000001210000000000000040000000000002000000000000300000000000030000000000002000000000610000000000161000000000000003000000009510000000001041000000000000004
  | 8, 16 => 0x1410000000000000010000000040100000000001210000000000000050000000000002000000000e100000000000000300000001051000000000101100000000001610000000000161040000000000004000000000e100000000000000200000000000050000000000002000000000000200000000000040000000000000000000004010000000000000020000000000002000000000000500000000c41000000000006100000000000e10000000000c01000000000000003000000001410000000000061000000000000003
  | 8, 17 => 0x5000000000000500000000c0100000000000e1000000000000002000000004010000000000000020000000000003000000000000400000000000050000000105100000000000000100000000000000000000000005000000000000500000000000040000000000003000000000000500000000c41040000000000004000000001210000000000000040000000000000000000000000400000000c010000000000000040000000000004000000000610000000000161000000000041100000000000a104000000000e100
  | 8, 18 => 0xe10400000000c410400000000d51000000000000003000000000000200000000000000000000000001000000000000400000000000020000000000004000000000610400000000000020000000014100000000000000500000000000050000000000005000000010810000000000c010000000000121000000000000001000000000610400000000000010000000000001000000008110000000000401000000000012100000000000000300000000541000000000000001000000000000000000000000040000000000004
  | 8, 19 => 0x4000000000000300000000d5100000000000000500000000c81000000000000003000000000e1000000000085100000000001210000000000c410000000000000000000000000005000000010810000000000c01000000000000004000000001210000000000000020000000000004000000005510000000001091000000000014100000000000e10400000000000040000000000002000000010110400000000c1100000000000610000000000021000000000000000000000000000400000000000030000000016104
  | 8, 20 => 0x40000000000003000000000000300000000000000000000000005000000000000400000000c4100000000008510000000000c410000000000000000000000114100000000000000200000000551000000000000002000000000a10400000000121000000000000005000000000610000000000000050000000000004000000000000300000000c010000000000000040000000101100000000000000200000000d51000000000000000000000010d100000000000000300000000c010000000000000040000000000002
  | 8, 21 => 0xe100000000000610000000000c410000000000000040000000114100000000000a1000000000000005000000010110400000000061040000000000004000000000a10000000000c41000000000000004000000000000000000000061000000000105100000000000000200000000000040000000000003000000000000400000001011000000000014100000000010110000000000000020000000012100000000008110000000000c8100000000000e100000000008510000000000000040000000000003
  | 8, 22 => 0x14100000000000610000000000021000000000000005000000000000400000000000050000000000000000000000a104000000008410000000000000050000000000003000000001610400000000c4100000000000000400000000c410000000000121040000000000004000000000e1000000000000001000000000000400000000c910000000000000000000000101100000000000000200000000121040000000000001000000001610000000000000050000000000004000000010810000000000000050000000000004
  | 8, 23 => 0x4000000001410000000000000020000000000005000000000e100000000000000400000000000020000000000002000000000210000000000841000000000000002000000010110000000000c41000000000016100000000000000000000000000030000000109100000000000e100000000000000400000000c91000000000000005000000000610000000000c4100000000010110400000000000040000000000002000000000000100000000000010000000000001000000009410000000001011000000000012100
  | 8, 24 => 0xa10000000001041000000000000003000000000a10000000001151000000000040100000000000610000000000c410000000000121000000000016104000000000000000000000000000000000000001000000011510000000000811000000000109100000000000000500000000121000000000000001000000000a1040000000000001000000000e100000000011510000000000000040000000101100000000000a100000000000000400000000141000000000094100000000000000000000000121000000000000004
  | 8, 25 => 0x1011000000000000000000000000a1000000000000002
  | 9, 0 => 0x40000000000004000000000000000000000000040000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1088 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1096 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 597 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 597 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919894914936432313710554382336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102965__k11_aux

theorem PEqualNP.Outside.V_meta_102965__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919894914936432313710554382336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919894914936432313710554382336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102965__k11_aux.upper, PEqualNP.Outside.V_meta_102965__k11_aux.lower⟩
