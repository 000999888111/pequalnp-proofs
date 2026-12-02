import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129166__k11_aux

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
def goal_7 : Nat := 0xb5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xa0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a0f5
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xf0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3f
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xa0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5a0b5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xf0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa0f0a0f5a0f0a0f5a0f0a0f5a0f0a0f5a0f0a0f5a0f0a0f5a0f0a0f5a0f0a0f5
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xc0f0003fc0f0003fc0f0003fc0f0003fc0f0003fc0f0003fc0f0003fc0f0003f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe0f0a0b5e0f0a0b5e0f0a0b5e0f0a0b5e0f0a0b5e0f0a0b5e0f0a0b5e0f0a0b5
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xeeffaabfe0f0a0b5eeffaabfe0f0a0b5eeffaabfe0f0a0b5eeffaabfe0f0a0b5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (3, 7), (6, 4), (6, 7)]
def r1sG : List Nat := [1, 1, 3, 6, 3, 6, 6]
def r2sG : List Nat := [0, 5, 2, 2, 7, 4, 7]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x53cc587c
  | 3, 0 => 0xd4bda944c4420860b9c4280c842da32b2598fd711283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5533f0c0cc0fe0aa
  | 0, 1 => 0xee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x530358035373506354033023
  | 4, 0, 0 => 0x5303
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd00f468f85f417
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a8f950b836952
  | 0, 1 => 0x5e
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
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

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 5), (12, 4), (9, 13), (12, 13)]
def r1sG : List Nat := [1, 8, 1, 12, 9, 12]
def r2sG : List Nat := [0, 0, 5, 4, 13, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3aa15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30f34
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_28
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (12, 4), (16, 20), (28, 20)]
def r1sG : List Nat := [8, 16, 12, 16, 28]
def r2sG : List Nat := [0, 0, 4, 20, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6ab4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x601c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

def isoMv_22 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_22 : Lower dom_22 roots_22 goal_22 5 :=
  lower_iso isoMv_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_7

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_22

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (1, 5), (12, 4), (9, 13), (12, 13), (16, 20), (17, 21), (28, 20), (25, 29), (28, 29)]
def r1sG : List Nat := [1, 8, 16, 1, 12, 9, 12, 16, 17, 28, 25, 28]
def r2sG : List Nat := [0, 0, 0, 5, 4, 13, 13, 20, 21, 20, 29, 29]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdc9a0b92931e1055677bcd0c4ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cf3333300ccccc0c30303030cccc00033003300888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x70f4ca14aa146884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x18dff6fd4a50f84e725295af
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ffe0ff8ff8f80c60d68007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7564fbb865805667e9bef7071f9f83f57a08a91
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (6, 2), (10, 2), (18, 2), (6, 4), (12, 4), (6, 22), (14, 30), (16, 20), (18, 22), (28, 20), (26, 30), (28, 30)]
def r1sG : List Nat := [8, 16, 6, 10, 18, 6, 12, 6, 14, 16, 18, 28, 26, 28]
def r2sG : List Nat := [0, 0, 2, 2, 2, 4, 4, 22, 30, 20, 22, 20, 30, 30]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 11
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8650176e2cb3b5cdef16efbc454ac5e943eba598dc4b61983abd69e604cc400564af0583f38351624531d1e
  | 5, 0 => 0xe374b20ec9b6fb73c84f0f71aeb30c78ad69f7798908f220586372364f93a7ba268f641116db9074
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000040404042828282811111111aa00aa0111111110282828280005555
  | 0, 1 => 0x151515152aaaa222555550508a8a8a8b41400002020202050504040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x735b473914c3a2473b14734143590473a9473824735643540432104
  | 5, 0, 0 => 0xc7352573520507354473521507321473e525035204735a25d73525073594
  | 6, 0, 0 => 0x73524
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf84a840a792a43e5255bc586c1ed
  | 0, 1 => 0x3dfcfefbff65efe80006929a4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe00a60ff80a63c40359c007c07f
  | 0, 1 => 0x3ffcfe73fe0d67ff80d603f80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 11
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf07bc758e17a4c91d3935756c50b462cbd212104b8ae3f5e6e57440963a7ba1b3d4dffb6221fd85903f3aa1e
  | 5, 0 => 0xecbe9476e7827bf7e17a4c91bc639874a757d74d8f1068275afd4e8e571d9d084f6588613c68d64536e74ff5360efcfa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x821010c20228406008080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6c018408
  | 5, 0 => 0xa2db6d168
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (16, 0), (1, 5), (3, 2), (6, 2), (10, 2), (18, 2), (3, 7), (6, 4), (12, 4), (6, 7), (6, 22), (9, 13), (11, 15), (12, 13), (14, 15), (14, 30), (16, 20), (17, 21), (18, 22), (19, 23), (28, 20), (25, 29), (26, 30), (27, 31), (28, 29), (28, 30)]
def r1sG : List Nat := [1, 8, 16, 1, 3, 6, 10, 18, 3, 6, 12, 6, 6, 9, 11, 12, 14, 14, 16, 17, 18, 19, 28, 25, 26, 27, 28, 28]
def r2sG : List Nat := [0, 0, 0, 5, 2, 2, 2, 2, 7, 4, 4, 7, 22, 13, 15, 13, 15, 30, 20, 21, 22, 23, 20, 29, 30, 31, 29, 30]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 10
  | 4 => 304
  | 5 => 1235
  | 6 => 1597
  | 7 => 387
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf06792edd42e50d5b4d25086514c4dc54eca49de4584b1b339652dec24c37e1916fad2c2054b3705
  | 4, 0 => 0x2c0cb4f92a175fd628d34f4f282fb3da27d9b243278e9b11272ab82126411a31260219ee24ea6fc0249df38c2365f763232a3356224537b2223e14e820e3d11a1f75529d1f10a7a61ef0b4d81e87a1541d3cc2211cf20bbe1cd265ab1cca51601c9e57761c3e3f1c1c1ae84a18ce003518ac921a185d4b3c1820c35b17d4dbb617153229165c8a6516031e9915b7048b14b2e42d13eecf3513ec035d13ccbbc013af082513ac63f612eaf74e10d7375b10be925d108d109c0fc1eab50f8bf78e0e70880d0c716c6009da2eb50968a3cd08dc338608a4f363087f1aa906f02ff00589ac67049626f2032d9c8f029dd0e7028cddde01f9924b007053610051e899
  | 4, 1 => 0x6695d53a6670f88362a1fafb621dfce461b5b7fb608bae255f296a095e9127b35d505df75d0907e159dd6f825931514757c2fb0856b3c18255d299a95419b444518b6f175090dd9d503cb6304e8784f14e7081114e02e6054d9204954d283e704bcad0024a11a933496a70094900146d47b2811c46f71e05469ebabe456ad726455d417642cbd1974291f6fe411fe85a40daff8040c9138d400f5e0c3f3d65f03e80fe283dc1a0773da2dafb3c372f043b9b9da03b7aa6ff3ad79a3e398fd545394d67da38136f9c3749bdc03749160036ec903d36534d6935e904c8357cc9ac336f5c5b3070fd832fc977282f9450a32f40dddb2f2385132e2efee42c661b73
  | 4, 2 => 0x9b74a1b19b1bdf559ace72f59a4dcb2b99d077c699907632984d8f1d980943c096ee905796a0efb4966806bf96172c4494f8a47a9486883c9346d2d092f3512392d85f55913e77a0913973279138d987912c43ed9100ceb390e8df398fa15e798e53697d8e2a8f528dc019048d4c6c258d2bc41c8cb880738b12ba338af163528adcff9e8ad25a83878fbe31872fdb1d8654cc948620239c85224eb2850eda59825f8397825bc0d8823832c18156bf0680aec0267fa1016b7e75673b7def56a67c62a9b57b673dd87b088b6f7847521c76bce0a9755cb1a874759ea473f1265973b6fc5d72fee5d871cfdc776d39b9066d3936616bc8ff0b68d698aa688afdd2
  | 4, 3 => 0xcee2f228cb07806ec9eed678c8d29b4bc83f4513c82a90dec7b547aac74e2e4cc744c118c6e5d589c6a3d2a0c5ab12cec50d64e4c4916c89c272e8a5c2628e99c242b26bc0058e5dbed577d6bd8fb931bd1f7d06bcc8f10bbc090e31bb9d0ee4b9c7938fb8fb21b4b8d4b473b8cdf683b8a9959cb7544d9ab4e18e4eb45a4404b3f62337b3c798c4b3651ddcb01382a1aeed4215aeb0b0cbae53d2edadd28d9ead7cf623accf2af6ab8774b4a9e0c842a9518f7ca8f0af56a8b7c8eda860456aa843223fa6a64515a632cbbaa58f41bfa56eac67a4ac1ec2a471bc59a3b1f8a5a3853ca9a1ccaff9a1921e41a11b86dfa0864b31a04be8c89c4646159b7f46cc
  | 4, 4 => 0xfd7e6cc1fa8b4002f757c688f63b96ddf4f345e9f4bb2c36f44d4534f338007df3124124f28d37d6f1d9ff3ff1bb658bf1527603f049974af00f1fcff0015cb3ee9d6e01ee4d9daaedd73737eb9087a6e8e045bee8a481b1e68c2826e67fa9b4e67a5025e622e54ee4bf5d1ee4adc877e46b0333e44d052ae42687ffe3fbd9e1e2b51f2ee1d01882e0bcbe19e0b694e7df46090fde13c13fdba9c79cdb169ddedb05ed73daba3ae4da9a8da1d64a3a28d5a190fad58d2bc1d28ef565d1cf43c0
  | 5, 0 => 0xd71b4850d456e8a0d44f9f00d2eab190ce4dbf20c6d93450c5791d30c1909190b321bcb0af6225b0ad778b70a5d32600a560a850a30ab630a08e6ae09df185b09d0f92f09c47abd098cdf6e09817176096e8fc90937afed092a5a4d08f9d472088bed70086fd875080ca30707ffd94007b5ce3a07885c5b077e78640776a8b9077546fb07588d380717744606f92cc606d03b5e069b383f06659fe006554ddb063e272506366c8b062dca8d06061d7f05db6a6c058742ff055679880554ea6f0499248f04281ca9030610f002e1b31102df94d402d422a502a8f86b029d4cb0028c45e6024967ae01c11a8a0180d0ae015f3c8e00f61291005d4f100018eefc
  | 5, 1 => 0x1b40054f1b34dd501b1232411aff798e1a91928c1a42306e1a4092d51a3441401a2ef6ab1a161e5119e4d0ad197c4dd51902664218d0f74e18ac921a189a2159187829c41866e18717f1b38517d7d95317c2dbe517981dfe178bcca41781fd87170044ca16e64a41169bd2bd15fa864115a00975159426f4157d36bd15759111156e96b9155d3bbe15431ffa151b00d8150740241491eb02145bc5c213ff38a713dbb482137b0cca13459e7e12fe704c1278d2a5124eec9a11d4b2b011bd14fd11a006df11968ab1114898a811189bfc10ccfa4910c19bcb10a86bb11078bbb51018e5201015baa50feccf1a0f8bf78e0f3654f20e408c470de437450db7a0e2
  | 5, 2 => 0x28d34f4f28cc21d428bf11b628aeff712849ac64282f3e5b28142b2928086a3c27984b3f273e19eb26e7248726b1e4b4263bed34261c57af26155c2225ff5cce25f295f425d1aee725b44c742583f8f3255062ac2533428d252ff26325257ed524c44e82240b760e23e62b5523c2ba19232922f122a33f98223e53bb2209678921e40fd621a0c204218ba1ee21363dc120d08b5f201075651ff09c851f89bcad1f768a811ea6935b1e7c3a271e3cbdb21e3657301e33f5ca1e2772d71de5ebb11db01b7a1da4a94b1d8250051d7fe32c1d7a3e981d20094e1d0e11b11cb9e2cc1ca2e1231c849e931c7d2c121c55e1af1c4ed28d1bf8273f1bac9df71b79f622
  | 5, 3 => 0x38b672573896439138488b553844b756382cacfc37d7aea337c305fe378c1b0b371b84b3369013ce366c5fa3363dd21436224aa835e57eaa359935db357d78d934fcad4934e1c1fc34d99ef934d27d1a34400601342673b33425f10e33ecb4c733538bf2334713133307bf2533024cfa32dd3ee932b7d0e832b5b9b8327ae6e83248e3cb3213d8a231ee83e631e5481f31d073ee31984cbe316de29631444b0c30b8e35d3006b4c62fc353572f7cff372ebe94dd2e2428f12e1358d12db9676b2d94c6862d8248312d5762692d4b8df22d32070d2cca2cea2c37a7012b44f2182af059c72ad58fb72ac3480a2a3e720a2a325f842a18385129e34f36291bd796
  | 5, 4 => 0x451bdb7745036f7f44e2e40544e2e2e444a482624412911343f2e07d43c95e8043b00bf243810f79437f86174345698a42fa314842ba23a6429ce1244225a6fb420deb1a41f7bea041f5461c41dcf81041d5ccb041d238bc4194ff27416ddfe6414bc70641337d7d412cc81d41137c8e40365bc44008e1ae3feef2973fe14f8a3fac56913f7822bb3f4592e53f17e2d23efd1d743ea20dfe3e74278f3df9a9973d6546793d3935f23d11f78b3c6d7e8a3bf343b73bedb4353bd29e293bb1f0283bb167cb3b7181083b4dd0893b1f8cdc3a97972e3a82c7723a7dc2f93a45eda63a34a70139eba08539b3f3fa396b74b4396158e43943ecf539314ab8391cb481
  | 5, 5 => 0x53ba0bc15320044e530a529052e47c1352dba43c52747fea523f5ecf521943f7520048b351de1dff51acec7451ac63aa5143f2cf51407161512b93ab50b4e1245075d7405074df90505b557b4f8cf1c94f179ca74da0cded4d5023304d42432d4d0a0c8c4c25b8844bdd0dd84bb4abfb4b9545864b6af19a4b1e834c4ac493834ac087c64a959bf04a8928b44a7280bf49f71fe8495fa563494c3e4449487b854947da1f491c6f9c48654d2c4854a3834852c5db4828a6a7480ad90047f0e4f847dbebea47cd489747700e614762dfe146b2eecb469e51fa4691757e468dbc18466aae9246656cff46336c0846197ec0455d417645449c784539501f4537d2db
  | 5, 6 => 0x5fceca525f44aec85f35f02d5f2b55115f0ac48d5eae352b5eab3c645e7af2095e774de65e2782f05de3e4a95ddb4b045dab739f5daad2395d7969465d5e61a85cf12d0f5cb5bdf55c9fa3ef5c753a365c73ab1d5c69de305c5b24605b7608825b563d045add45015abbaa7b5a9662035a69a60759ca116b59c66b075979136159666799594d541759477a1458dc719b58a20757583be24f5835cd1f58259434580ab8e458031a0d57fff03d57e8b57657b3778857527107571d1bc0570d268756f8fd8156db935456abb129568f71a4567b1d0e56693d7e562e2db155a08ada5596759755852b3354b9f2e554acd3b1547580cb544cb29153ceb61d53cdb7d8
  | 5, 7 => 0x6b3bd49c6b09901a6af108df6adbea0d6a9eb3526a9125cb6a71f7566a49873a69e9323969ccc58969a2fba26995d09c6972ffe8693e5c8b6926d9c868efff1468df3f9e68dac4fc68d7d5b968b96aa668afa82f68ad0012688a720a68402b8c6834a53e6825398f67a42920679b44af678b675566fc433566a8ea68669ac8af664857d06631bcce662935d06623efa265d1ab73653125d864c3202f6496a30e648b33466419024e6405edcf63d6fbf463c0074b63a752d963a025ff6345d9ca630be36162fcc67f62e2667262cf5e0962b4f00062ae1131627b7c5c626bde12623f718662336687616cd62c6137965960bdb11c609d4c9e6080f7f16039fe19
  | 5, 8 => 0x7620a4e075d9fcc275b9e13475b5432274c5e24f7478a4c07471522a74678ed0742aff2673c4101473a2662673921f3a73825c337365857b735e1f8d734cdbf972b7c26f72b6cf2d7281784272742f61724ccd03723cb278722d80207216b7ce7212fb967211ccb0720f1d5a71f284d371c442fe71b5521a71907e25715ff84a710be57d70fb99dc70f715c170f2114870ccd64a70ba3bf570b348eb70735f8770711180705f695e705a30897058a844703414516fcb52c86fb3eefa6fa892f46f6773a16f5b169d6f4268d16df6ce746d425cc36d3b6b5d6cce95706cccf7716cb7c8256c7cea506c7bfc6c6c75c69c6c2093706b9c80086b874d4e6b3ead62
  | 5, 9 => 0x8450c7bb8426bc98834ae0eb830a078c82f69f4f82b7ad378265aa0281e8918681df6aea81b1045c8164523c815aa85a80d8beb680862f0f80458e5b7fe4afff7fd8b6097fb47b607f8f49c67f5bb9ec7f3ee2277e3297aa7e2fbda37e292a767e1a9ed17df00a537de4a3f17da204fd7d31c2747d254e837d12a0497cf80eda7cab58a07c90a03f7c8f4de77c7d70457c7656dd7c1979c07c04194a7ba1cf997b668af77b634d937b19eb357b10fe027ae2dde47adc9a1e7a7b27f579f0e141799d947779800ea679575203791bda7678ebb5e078df6c37784fe210777f1efa77691326770c1e5877003d4e76c636d076a18ae5768a3424767365da7637a1cd
  | 5, 10 => 0x904c50919037f7089031fcb18ff38fac8f8502b68ece1de28ea202578e7f07338e72c1b48e5467c28e48938a8ddadbe58dc709048d8849158d5d34da8d4247a28d4029b38d3645e68d238f238cd627388cb2da2a8c8e0bc58c85fa588c71951f8c1b69b38bf3596e8b88e7d28b7e27368b3639d88afb88e589debab58990b9f3898da0bb8986d0dc896a30a4895fa35288f08c6d88db9cda88b3ad1e88564680884ca98d8841924b88216628880626a887cc491787c5c6c387c4884a87bd00c687aecfda879a9f3d86fcd6f6869cd45186184a3485c75b8685c2328385ac70b3856db761855585a8851b4d95850e1cb48502f7c284ce4d8684a86df6847cd18d
  | 5, 11 => 0x9d012e019cb9182c9ca8e5689c8e03f19c2f41319c2b2f009c272aea9bb367c89ba5da319b9231d59b48673a9b4362c19b24efa39b1bdf559b0b8d6e9b0af15d9a8041ea9a6ee8889a4a99b999f818ac997114ce99522cb29930ee099924b5269912834198f41d8098b3bfd59869964e9821d9ff9791ed7c978f7c7f9720ff2b9693a3d6967339a896613b959643b6e1962a726d95e4c054958d68cf954bae9b95415c20952117e29511b840950e133f9507132594f82a9d94a8af9194995d1e946d8b6e943bae23939ba6ed93176acd92c193f491ed047191ea56d191c261e491b7bcc9911a27c29115234990f6b48490ef33f090dd4df690cf0eee907e8a0f
  | 5, 12 => 0xa8bfafbaa87c8019a8773074a8719887a85fcca6a8537a75a8435258a843223fa812ce48a7a22511a785d4b5a7857b0ca752a916a6d3b7ada6c2bc93a632c3bca60d65dfa605aa36a5c18641a5b1b8e0a5a091e1a5984811a5781b63a527da18a4f3cbe3a461df59a453d80da41c02baa38e0f9aa3650ab5a33f1c4ba2e5d274a2cbf7f3a2950fe5a28acef1a274f104a26101b0a2568b24a251c45da23dd3ffa236c284a1e719efa1ad441fa1a53fbca187484ea157e816a15460d6a0f103dfa0d1292ea0b1dc2ca0a8e27ca071f6599feb83779fb7c8cc9f374c9f9eb332a99e8f04729e8b9f749e4d5c789e4954719dff7c089d9195069d7091849d28de3d
  | 5, 13 => 0xb8959497b87e7a5bb85eeda2b782c4f8b77dc07fb754bcbfb748ca8eb73651f7b6f3a10eb6a3bf79b69e9940b633a7bdb5d632f5b5bae030b5936d93b5308e6eb50aa118b4d663eab49f9587b4969cdab4011a49b3a18c1bb33998dfb2002153b1d266f8b1c8d2d3b1affa79b1a62712b195624fb174a551b1143d87b0b8c1eeb05782c6b03af4c7afe6ce8baf81fc54af707e67af2e8359ae6f6a71ae0880a5ad78e2d3ad6c6461ad3d7414ad304b1facf9e106ac9c6973ac9766c4ac65b29eac582cd1ac227bfcabeaae68abe5a9efabd7af47abadd49cab86278eab67bcc6ab605520ab22c811aade59e9aac76ce4aa598c49aa4996e0a9f6aa82a9645cd0
  | 5, 14 => 0xc5933d57c588cabac570fed0c5159a3ac5099461c3e554f7c3d18329c3c53f4cc3b47802c3a5add0c35d885fc325a99dc2d66ddec2bc3e72c2a26881c27ed4ffc27735d0c24b7868c22bc53cc1c71571c1103d6cc0f9a1eac04d0d2bbfc09ce4bfa4d19cbf6f3609bf638407bf09b84abe673821be5d2939be4d9118be2748cabe0621a8bdd6cf86bdd24ba2bdbe712abdbdba87bdb6591abd98410dbcd490a1bcac5417bc6e15c5bc34d9f5bc15c84cbbfe647ebbe00096bbb78c4abbb5e538bbb563bcbba2e4c9bb7a9050bb48c512baf449acba9b0ae7ba4ec043ba2d7376ba0389fbb9a343b1b99426cfb98b2028b911fd40b90ecfe2b8f8a51db8c671f0
  | 5, 15 => 0xd1250926d10a2a15d0e336d7d0d593cad054d8f1cfb26993cfa6ea90cf984260cf547d10cf0e2de6cf052cb9ce83acc1ce5681e1ce41abedce1c5171ce063bcbcdfcc61fcdf71ee9cd53b02fcd39c9f0cd34557ecce787f7cca5c251cc9550efcc91c2a1cc737b21cc2dfdc2cc175867cbfded33cb974d8bcb894894cb720739cb54c093cb01915acaf10771cad33893cad06cbbca10754dc9ed72d4c99d7581c979988bc95b8a82c9498ff4c9395c04c92ab3d4c8d412c8c8ab600cc8608d8ac8590fd7c85335d4c83f8537c80dfabac7e2e67fc7c7bd63c787d2adc77179fac75760edc74e8b61c6f6c9aec6f43d75c6bf3348c6b59697c67060ecc5eaa1bc
  | 5, 16 => 0xdd370ae2dd25838fdd061affdcfc4be2dcc385a4dca854d0dc9e51ecdc12c78cdbbf2ef3dba44a38db97c49bdb825ceadb2033dedaf78518dae7503eda154bdada10b3dcda053b21d9fde80cd9c1cfe0d9abfe24d96651b8d8f55b25d8f4edf9d8c0382cd8b43212d8852dadd877f74fd7cbcd18d7ae8fe2d7a11a85d788a1b7d759b13fd7335c1dd6fd6636d6c5f57ed6acdc8fd6738bd2d6645e61d65e7130d63bea26d631c415d62b11e8d5f51104d5a190fad56c0ab2d54c39d5d53c3910d4332b4bd3d22e23d3b6cf09d3aa66cbd3a99331d39834e6d35853aad3025240d301f8bbd2dcc51cd2a78ba4d2523a9ed23c988dd2179f21d20ca807d1c7835f
  | 5, 17 => 0xed1501b1ec4e8478ec4a8144ec33a2bdeb8aae39eb06f364eafa18b3ea9fcd30ea94bc2fea64170eea63847eea53c5b9ea13483ae9b434fee9a88f7de98686a5e9140821e8fefd24e8f80503e846b547e832450ce7f21606e7deb2bae7d63d92e7bb4bc4e7b86343e75566e1e705f049e6d9d631e694cf1ae6620d4ae624c07fe6191b5be608ddc3e607ee71e5ed6e6be4d1df0be4251acae3ea0e75e3b70c0de3b3664ce37ca7cfe370825ee2cc9f7ee234b5a1e1c75054e181fe4ee0d5c46ee0c038a9e0af2babe017a13de00be0e7dfbce4f1df3f6f0cdf0d7e08df04fc3bdebfaabade73046fde61ce18de484e90de36876dde2ab543ddd79997dd8aea58
  | 5, 18 => 0xfbe54d1ffb3b03dbfb1bcb4ffa178581f9cf093cf9c35857f9a6d6b2f98f0b31f9646947f954a8c8f8d342bdf8ab1259f8578d44f83a821df7e8f55ff7df9102f7bf68def7994e06f72e066ef6f3c76af6ebdffbf6ba8b9af6b3b5a0f6ab24f1f66a4ed6f621cf4ef60f0cd3f5c358b2f58b835ff57c2041f4f3e541f4cdee43f4614168f4388209f428f556f41fdd0bf35b81f1f352d620f313b09ff215c34cf1ce0099f1bc039cf1aa2460f1244ae5f0c30e92f0b838a3f077fe3df0434c11f03ab6f1f03458f2f0161e09f00c2b95ef1bc730eec66cf0ee5ee8a2ee4d9daaee2d7f5eee2d3186ee294dccedf7d04ded5e2270ed54009eed2dd4deed1dd894
  | 5, 19 => 0xfff81154ffe47dcbff8f4606ff0d90abff092a8afe8e7ca9fe5734cefe36786dfe15da8bfdcfbb8bfdc2d9b0fd83241cfd6a0adcfd5d1dc5fd41f017fcb176e1fc457397fc35defcfbe9478d
  | 6, 0 => 0x7885c5b0776a8b907685c72074d60e106ea866e06c9f03806c052ef06b55367067813d80663b0240655890d06324d92063034fb062a9c1a05bfe30f05892043057047e9056ab237056940f2055b9de50559aba1053c97140532dce40517f4bd0504599f04f2711604d48af704c01d73049871030496729d044f3628043905ff04348c8e0427525d0426ac8b040cbede03ee75ea03adfe920395a5e6035f4dfa035256e0029e2278029aafff029915590292e66d028c45e60279aee40245d77301eff17a019ff3b8019b5fa40184e153016d92120156ea1d013bd27000e39ab300dfd25500b2a15900712d2f0064c3c80030a7a200177bbc0006c1ac0000d8fa
  | 6, 1 => 0x1286439111e32e9111c976d111bd14fd11b0f68811a013d911929912115af43c1154e887111ab21910f82fb010e392df10b2e77d1098d1a71064ef0c103ee1de103ad6211031bd750fab6f6a0f72271c0f0d163e0ecd1ed40e97e0e60e96bdf70e6dbea10e063a530df18fe50dd90e4d0dc07dda0d85275b0d8096580d7a72cd0d7021030d6391210d5e3aea0c57b3560bdaf46e0b913d0f0b8648070b59ea290b34ca090b10d9d80ade97f30ad0c6ee0ab221360a71277e0a2eeead0a06781409f7608009c259b109c00d9a09b26f1e099ad0940992e3040976a6d00943acdb090255e708f9d47208d8769f08c2875d0890cd08088bed70088bbdd5082f08e2
  | 6, 2 => 0x1d010e751cebad9e1cccbf621ca642361c7ca1a11c4e1fac1c4ae2481c401a721bca72991ba7898d1b8933b41b6f9ca41b2ce8521b1ad9351afefac51afd6bac1ae49aed1ae126f51ad135db1acb54c71a848f5d1a7ccf611a6599201a4a54ff1a2a432819e112d819d16ab819c85ee919c700ec19c6cfd0197507f618ec160a189da5cf18906699183324fe182aa38917f89e0017e7d20317a54eba1791d09916c1917715fd83de15ef2deb15e7d96d15b4877f15b1772f15ad7704156039751558e6df14db4d2d14d4992f1491eb021473c8df1455f85e145419761434b78c13f0992913db48e6135bc4161359a39412c5061812bc918812b9fd4d12a8ee77
  | 6, 3 => 0x240568462404385c23f5406423f19c4123d9e94023d3edea23831eed236065ca235c447b2316471122e05a1222de71be22b77649226bb6ac2221f28522203dfa221a68b121ef889121edf97821ed4c0f21e42c8b21c6893b21c0536b21b3d47f219a76de2185da0d21831cb0215660b420fd10f420efd0ef20d08b5f20cd9b9720c04abe20ade5f020576946204e41f82033c891202bc0f71fe940211fbf2e5a1f8726571f33e8d71f33bf081f2ad39e1f1cfbd21f1426041efdf5251ef361bc1ef2cb391edc3e811eaf1b371e88927e1e56bff61e33f1491e2551cb1e22dd861e1e9ca41dedd7871d92ed551d8a038e1d85073f1d4d907d1d16262c1d153ea8
  | 6, 4 => 0x2de8fde22dbe63ba2d87835c2d75a07a2d56fdb32d2a35522d1e777b2cbe66202c9a21ca2c65bbeb2c4f21532c4aca1d2c2b7ae22c111e9f2c02681d2beef5472ba71cdc2b8d37462b8bef982b55bb882b4bf82e2b2a29442b2489912b0f472d2b0e19942aab74332a51c5592a4288eb29c3318f29bbdef9299c2bcd295898bf294bb8b0293ddb352921a13428aeff7128ae69ed28a8ac5c2870710527de7b3b27bebc3027b9bfe127b3f4b82780e5cb2757c8e527187daf27098cc227092e3226b1e4b426afbc26267c5f242656cead264626ab255fa915254f218d254918ad2515df9724e9217024d6feba24a5a36c2492e0572460e84124360279241cb7b2
  | 6, 5 => 0x3824e1f737b700d337967b25378c1b0b37892bca377b388b374ec3e5371ea6523674fd843673b324366c5fa336348a503625859835f5a7f435eb5fdb359044463545a123352342d834e7c59234d8e96534073bd233feff82339fd5cb32f3ca5832dd3ee932bcafdf3289e929325ff708324d26f8324af4553248e3cb3235091b31fe549331f5e56f31f014f7319386a431931c04313b98a830e3bb0230db246130adda62306b573a306478043056386830296d852fc3d5952fa473fc2f8de88d2f89970c2f7e16752f7bd1d72f30283f2eb8aae62eb3570b2ea1a60e2e5513572e4bcf092e4535fb2e440af22e3442c12e2fcfe22e2c4abc2e274e6d2df087b6
  | 6, 6 => 0x42973adb426edd0341f7bea041f0a53841d8989441ae5c7341a3ec6e4190773140dd9bee40a33cfc40808b0b4075835a406cc953406b3a3a4050bb40404ed2f840440cb040302fbb3ff7a8783fd684e43f04b6753eea90063eb4bd733eb2418e3eaa30213e8876823e57034a3e2e8c393e1cf5293def5a113da0d34f3d907a1d3d8ece203d867f143d29a1b63d1433643d11f78b3d0ebf9f3cf96d553cb1320b3cae9ec53ca69be13ca4834a3c9cfad33c25a55d3c15c8033c04827f3bc184153b8e666d3b6583fa3b49228a3b3db3a93b14c2363b125f053b0cbf523b07acee3a70df563a12996939c2a12f395e67b7391c7cb838d86de838ce1df338ccfae4
  | 6, 7 => 0x4c25c57e4c10f2dd4c0a5cc64c06f15e4c0581404bd22be64bc8464b4baf01994b4d3b454b312b954b26bf0e4a7d12704a489be14a3b27714a31210f4a00aee549f33c6049cb161649a10af3494368804923ac0348b79b02489b10c6488542c2486d696a485001e4482544d747d50733473cff1747324908471c606646d4f6b5468606aa466d2e50466d2e0f46530d114604727f45ba7bae45b2874045705cb8456d0ba0456bffb4455304644535ec66452f2576452cfce845224bff44c6f7ff444c9f6a4426b100441894a9440e61db43ba9096439320594388078c437f861743664e29435ad26e433e567243395912431c535843023e3642da884a42ceaea4
  | 6, 8 => 0x56ad6a62569eeda5568f71a456579c51564c93565634419555dd411155d8339455beed6e55b299f755a81a55559dfd26557b7abd556310e1555f6b0d550d7fce54e9a06554b1cb12544d4f7b54206d4c53f9558e53c2e1e5538d03785382dcac53478b6e532c9d76531539a8530b9448523b009f52085a20520444a3520048b351e185f751d85a0651c0976d51be29725171b7b95103362d50a60a2b5060caec502b56044fdd471a4fabd24a4f75c2cc4f5a4ad44f179ca74ee958f44ee47eff4eb239ba4e89c3214e7adee24e6adac84e6077884e53f9164de175bb4dc6f7e84d9bb4834d67988a4d4d47534d4a7ce74d23afea4d08c7c24cfc48ec4c71d22d
  | 6, 9 => 0x612e003e612db62360bdb11c6085dbc960439dfb603fd900603c1c506011f9b35ff03dda5fecd8325fd924e85fb0335f5fa419185f5b99d25f5480e85f1d26105ef01b2a5eedb65d5ea6a27c5ea605df5e645de55e2e0e305e09dfb85dab0ef05d172d1a5ceba2ad5cea13945cc7954b5ca5ef9f5c9b4d865c9023ad5c7473145c0c43765b7d508b5b1f599e5ae5dcc15ad507995a9b663d5a88619a5a80ceeb5a7278f85a6ef1c65a4974135a2f34b659f6b9fb59b08543599be9b259362dbb592789f058f898da58f770b158ef21d358c15e0c58b80299588eb700580fb53357df4645578b542e577b86cb57715f435731a6be57098e9e56c0347756bd89a0
  | 6, 10 => 0x6a612d406a0382f469ea225669c608fb695a49c76937535969237d3168df591068d4455768d180ae68b6d05668b1fc6168afaaab688d45ed68878369686f67626857185368523872684856d8681dcdf967dcaf5867b21269679d2b4c673ac15666f5d4c366dc5ccc66d4d2f866d2367166b42c986696d044668dcf13667f883f666b523a661dc1eb6601b23b65b1089e65aa3b366594f8d26568c27d6560544f6553d3cf652c653264acd40164a41e31645d4c316421dd7263de4a64639fdcc26369f3f2634a1bfc633877d862d40d9262c36fa262b6f1306257bdda62446dd5623f71866208524c61b03f6d61abd64261a57d5b61534b90613df5a76130aef8
  | 6, 11 => 0x7743d1ef77338624771a614f770aa11376c8e5ef7627cb1775d1d121759810aa75611ce6754192977505e88a74a2da8874984b0e747db2937427bf0973a7b608735aedcc72fa31aa72c755ff72c469f472b31aef72aa997a727696507240f9037234ab517217d8af71bd287f716879bf716248b4715ff84a712a8d65712822f7710075e970dd6c977058a8447041bb3f6fd3daa46faadb4e6f6d77376f4357006f0dd68d6ebc63f86e708f1a6e39fe156df17ecf6ddc0b7b6dd999856dbd709a6d8d57066d1f6a6b6d18111b6d1592776cfeed1c6cbf40b06c4f30ed6c3d0aee6ba18ece6b83fee56b4d37b46b36c96b6b101a886af269be6adcad596a8cb51f
  | 6, 12 => 0x819016a781549f8a814d64868143a69f812fb2178118530b80f4deab80f2dfb480a479a6808d7c8a801559427ff512bd7f3ee2277f3d79357f23ee957f12d6487f0f2a6c7ef39ffb7ec4255a7e6481407e3a7a987df8c8b67da39ca67d12b4f97ccf0b1a7cab4ef27c90e31b7c67e1437c55682e7c0e738a7bef8bcb7be04e037bd1b70d7af848917af0c72d7ac9be557abf87967aa9a8aa7a41f1bd7a3f244b7a26226b7a15449479f92a8d79dc82ae79d99a87799dd88079772173795c347279418cbf792fe1c679102e9a790fcc1b78eeb37d78a2a6ce789c38d67832dcd878147fc57811934277e0dc8977d9bdef77ccec0c77981bf17794714477771565
  | 6, 13 => 0x8daa5edc8d9145ed8d4469a78d42da8e8d3482c68d2d1e438d1b37728cb4ff0c8ca88fe48c85fa588c7242ee8c3981a38bf7695e8bf165c88b967e3e8b91934b8b2dd0538b1923c28b1794a98b0515ed8a51f6aa8a404ee78a31b18c8a23523589f056ad89e6621989df99b8899ea90d8936a3fc8919d9c188f1116588d9aabb88a20f6c889ff7f88854580f87e6191d875dd3578749a1ff874163cc8673f0458627377b86202099855da743853aeb3f852688098503d61884c73032843bd4ea8418bedc83fb34b18370973b833d4ca783311a818320c26b8318dd7e83126720830bc18f827ee24d827c021681f04f2081d4234481c3ead281c2b0bc81b3d79c
  | 6, 14 => 0x96ba7eb896b4274f96a0826696878fb096648c2995f1e76695e579eb95bfd2c395bda0749578d28c95646979952cb7ee95298c72951af0cb951290bb950771c094b97a6f94588b6193f8a3bc93de5da893bbfa48939c72a99387205f936ca40193481939931939ae92fd580192d1c91592be425292808702927b3e35926e4a189264f7ea924fe664922202d192049d3c91ea2d7e91c33209918c12cf90fb445190f9b53890f51d3a90da2d8190d388ec908c962d906ac0ad905576f3904abb169031bdab902dcbfa8fd957578fae01a58f95ef7f8f41b4968f377cb78ef56faa8e7130608e4e61238e4314e28e419dc98e3f7ac88dfb57d88dd35e328dabedf5
  | 6, 15 => 0xa278bd41a27861ada26f1797a23f864ca22e59fda22dc980a228c507a1f0efb4a1a57486a1a53fbca1729185a147eddca11fbbd8a11e9893a1020687a0f7be21a09a82399fee74229fed01919facf2d99fa241f09f97b6d89f8f9a359f76115e9f1e0d229f16ae6a9ec269cf9e929a049e6f3c549e55e9609e4291d29d726ce09d59bf379d4921479d3ca2d59d35b24a9d0929dd9d048e5f9c4c4a2b9c35f1129c2be3c29c0360049bc5fa859bc42bb39bac9a199b5c9c6e9aff1a369ac599639ab69df19a567ad59a54ebbc9a35e5049a1c3c8e9a19d55499e65bee9992a70e995bcc9498f1d36a98bd74f098b3bfd5987ca09b97d2673b9791ed7c96d84f39
  | 6, 16 => 0xadf59f28adf1bda0adc1e8b4adac9367ad99ae17ad8eaf9ead4eb834ad3f2688ace23b4daccba1e5acbaf690ac355d76ac32a5f8abb257a1abb03f0aab287fcdab111a20aaa6aefbaa3feb4faa36928faa187b12aa123b3ca985995fa9495b66a927693ea8dec163a8ad69c2a88e8dbea8363514a7ed3effa7e02011a7d92971a75c679ba757589fa742c994a6f2240ca6f094f3a6c2bc93a6857731a66219f1a6319f7ca5d11e0ba5c28b0ca591ef98a580b944a57d1fdca5781b63a5404610a4fc6b94a4e4dd69a4ce50bca480a4d6a470233fa46ef862a4515ce3a44ef804a44a7c06a439f915a4123e3ca3ea6067a393a93ca3736637a3368cc4a2b1593d
  | 6, 17 => 0xb7f6a156b7de38d9b7c8edd9b79011a7b7851a93b7484ef4b7310097b70a329ab6f9e15db6ed92e8b6d73950b6d3e6aab6cc30d1b6b7f65eb6879e2ab644d073b5bae030b5877b7ab545393bb526a223b5213178b504667db4eee7b7b4ecc334b4b424e9b4632db4b436de78b395e03fb391219ab381053cb32af961b31a485ab3116ecfb2f4b147b2d15bf1b2bb820eb26b89d4b26530efb20034adb1e8acacb1d1db1cb1b48efeb1a2b578b198aa64b19878c7b1178c07b0d0c190b0c3d634b0b3729ab0a7c1b5b08b4010b07d5c4bb066581eb05d3702b0328fe8afd082c1afaef8bcaf8f7bb7af81fc54af621250af41ccafaed351e7ae8e567cae495408
  | 6, 18 => 0xc0efc6a9c0ed500cc0d8313ac0cdf160c0b5dda2c052f927c0513feac02a3127c004eb12bfcbeb1bbfb5baf2bf8e2810bf74123abf0bb1b9bec1868fbebff4acbe76b458be69e4babe642fe2be1a19c4be04fe4bbdb6cc26bdb4a4bcbda0704dbd741f32bd71fe8abd6c3348bd39b739bd2f62d5bd139c61bccee9c3bcc463c6bc503719bc3ae2e6bc34d9f5bc2bcc33bbfe3c36bbcf29ddbbc95844bbbdeb98bb9430afbb7d8dedbb36063cbb02a347bab02339ba483c9eba240f09ba1b872db9db8fc3b9c3fe32b9b88c03b9b34a3fb9a60c9eb9a23065b99426cfb98f9e6ab94db0a7b900fda0b8d6d1d6b8bf6e08b87fb2b3b8312347b8064da0b803f3d9
  | 6, 19 => 0xcc6047d2cc59c83acc41a51ccc15869acb795abacb0dc3f6caea9644caa7c88dca84017dca4256e5ca1ba124ca1372eaca10c0f8ca036c4bc9f737acc9f619c8c9ea7394c9e0f250c9c7663bc982ef46c95a66bac94a7b3fc930f35fc9192637c8f6e205c8c74f6ec8bc31c7c87e7fbec877e7c5c85c016cc79c288bc79a72c0c757a961c715adffc6d13878c6780fdfc67060ecc6178718c5df1223c5d79d6bc5cc6c5ac5c378a6c58ac792c5734204c50f97f7c4b76331c48378e5c429d7e8c4245ab2c36d2b95c305114ec2fd7277c2bdc5a5c2adf22bc274224ac232085ac1d7ff42c1a21ea2c197d21bc1960006c16395e8c12e99ffc10578c8c0ff7e30
  | 6, 20 => 0xd50fe13ad50e0868d50d85c3d4460c51d43b20a7d431abc3d3d22e23d3afd9f1d3a7587cd378bab7d377850fd36907f1d32203add3150e8dd302400dd2ccdcd4d2179f21d1f69b9fd1d7174cd1cf2b62d1a7bff6d15824d0d0ee497bd0cac924d0bf6d1ed0aae80cd094d42dd082d7c7d0580220d0331386d02b7e42cff07dd2cfe24645cfd2ad51cfc5b831cfbd835ccf90fb78cf8cbd3dcf5c9322cf1db65ecf151eefcf0bbda6ceddbc7ccec848c5cea8d45ccea74543ce7c875cce41bb0bce32d042ce0cd204ce0904b8ce063bcbcdf71ee9cdcea24fcdc2b693cdc08959cdb1c19fcd7a279bcd39c9f0ccdc27e6cc8472d3cc789052cc75139ecc6e2d00
  | 6, 21 => 0xe2295b76e214b9b9e1feeceee1fb1143e1dd0a44e172759ae1489685e11d824ae0f07663e0cb558ae0c8e43fe0ba53aae00040f4dfdfe77bdfdd9d34df821d39df2ab80ddeee62b3deecd39ade7cb49dde6f5347dddf17a1dd370ae2dd3053eadd205692dd028f00dcfbf807dcf9c580dce55545dcd6ff52dcb37b25dbcafc70db5aecaddb59c1c8db32cb6bdb2bc58adb1c88f3daefdf6cdad3353ada7a3d0ada58f374da483e24d9e7b486d9bd6f26d987a8f6d986b4c6d96e14f8d898c7efd87e4608d83cb9eed8239297d80a6b6cd7e00117d7b7651fd78a4004d777a883d710d90cd70ded35d70ce76dd68e697bd6614fe0d6467d16d5e24e13d54e1fab
  | 6, 22 => 0xeb5a1574eb523aeceb4987d9eaec09c3eaeab69eea594d48ea33d2f9ea30103aea040451e9b772a8e99f47b0e99d8a4ce97fb6a1e95f5046e951663ae93c3838e904e64de8d24311e8c3809fe8bf70b9e8824845e828b46ae7bfa2fae7a1aea2e77550cde7524347e709ec39e7033271e6ed46b2e6eb1e24e6a6de37e6775f4fe66fe3d7e62c312de628bf93e5570a1be5307e86e5237dcee50174b2e4e4698be4da7532e4d3f2f1e4c86da3e497ece1e4704c9ee46cd8a6e42cfe3fe420e1b6e41b01e5e40a1b75e3f68882e3b0bed6e3ae9648e36eb5c0e349d21de345b4dce3331b67e330a9abe32f44dfe325ab6ee30d3bb0e2dcdad1e2c67b84e22aea8f
  | 6, 23 => 0xf517a149f50f1fd4f4b5daf5f499cb45f4621271f449afd7f43243c9f42e44f7f4209027f4079903f3d3624cf3cc10c8f36b39c5f36a77b0f368c2b2f338b215f333b5c6f3336472f2cb78d8f27c52fbf2447b45f23239e7f2132860f2058553f1bfc978f158452af0d009e3f0985d58f04fde12f03d9665f03b6dd7f022270defbef4c6efb8dc81ef96ad97ef362d54ef317dcbef211502ef11165aef08b4aaeedc8d8ceea19148ee9510b5ee37b7e5ee294dcced92bcb1ed58c996ed3243ddecec177beceae294ece2f8ceecd2d0b1eca1f8c2ec84932dec837c8dec7cda3bec47bcf0ec2950bbebe2276febd1bea6ebbed021eb79ab29eb6ce44feb633606
  | 6, 24 => 0xfff81154ffc03c01ffaafbd8ff95499cff390ce1fed54e56fec2dfb9fe96cb13fe930854fe47493ffe45f65dfe3503dffdfb4080fdf2dd3afdbfbf92fd918803fd5a1ce3fd42b915fd3b71c7fd10c980fcfde81efcf3f22cfccb97e9fc8998adfc403e86fc1db97dfbd848e7fbc74c42fbc0baccfbb44ba4faf7c734fad749dbfa0ac687f9a9ed30f96151e2f90d28e9f8c1616ef8a656a9f8578d44f843de63f83a821df7f7e5ecf7f4bb3cf7c91738f777fc54f77033caf74a156bf6b5e703f6ab19b3f6a7c1a1f68c4563f68461e1f679fddaf5ed9449f5b03748f5a3bbe0f58854ecf5810321f535d4def52fb5b2f52bdc59
  | 7, 0 => 0x2bf9d69a2b7ff88c2b490f632b24899129bbdef9289999ce27bebc3027b9bfe12726249d26b84402266c889d25bdec56258c480e251e67732515df9724d5e82d2497746b22fed1a021c6893b1fe940211fc3c26e1fc249c41e69702e1e3bac671e2551cb1ceeb5ef1b578f6c1b2ce8521b184b811ad5fb6f19d64832199f5f9318a6ebd11843313c17b54efa162c98381463a74f13f52d3d13d00c0b11bd14fd117fcf9b11294ff4105d54730fb522fd0f837eb50f7afd400ebdb6db0e6dbea10d0dfe170b13579c0ae759fb0aa74b430a9c9a5a09c6edc50974d4bb090d6eb407d6cfc00755e2560752e6ef06257e5f0550d33f042f0bce028c45e600dfd255
  | 7, 1 => 0x567592ac56740393564c93565606e48855e50f08556041285553a5b2551e732d54b1cb1253b9c92352b9fb645171b7b9513ae4334f96a2a94f6aa5084f6731104ea7eb694e94281c4e0ae47e4c5a1acd4c17dab44ad7f59e4975830c47f6507147dfadaf472e25f7472264c646261df44538f19844b9308244b7c7904490575344686d624428d30543932059431efabb431deb01428d0354420b31764207508d41fd8d2041e99b3c4188c1e5415bb280411917064043c9fd3f56d1093f1826db3d11f78b3c94afaa39c2a12f38df282538748005372727c7335659d632ab719231c1c23630b117c62f7dd14f2f36eac22e29f9062e0794482d2c60c42c4f2153
  | 7, 2 => 0x7d5c793d7cb1f2f17cab4ef27c8480f57b352e8b78a547bc77a09d667529471774efc03773ba35cf736c0bfb7308fdf971afabd1712ca5fc712a8d65701649ba6f92c96d6c3d0aee6c18702d6be43cfb6afb079f6af269be6aba946b6a2a836969cbab3e6964aec2695536606894e69f66bb13366490fcc5636bbcda62ecbb3b62c36fa262446dd561b03f6d6011f9b36009783e5fb0335f5f9423af5f84236f5ef517795e59933f5e2e0e305dd68d6a5cc2a3575cba21e25c5b1f095c529d945c34cd135bd2e1d65b37eecf5b35c6415b21c40c5aa3dacd5a9c45fa599be9b258e6f25c58c2679458af97845877a65c57e66fe5579c512c577eeb97573d8064
  | 7, 3 => 0xa78f0814a643329aa4a088c4a468a341a385b72da2b1593da25fa3a0a2514dada1cb2f68a0d53b08a096d74e9ff48b659fd341cf9ee863539ea754479e13164a9dbf89be9db708499d7cd1db9d5a4f729bc0cb719a8a2f959a2d7b7f99c05aac992a284c9921a6d7990f53ed98e3564c981c81d1974979bd966897d695d2cc1195a5cc9d9515d9ac94580ad7932c0ffa92b4184b925b8bc491863ebb91223d3590a071368f5b40ab8df8ce198dd2e6d98d14c11b8c7d293d8bf7695e88a81302887f5fa987104e6185cb8e45858d3dba8508766b82e681a38215fd6d81788a918140b06480f7dc4880abcf997f95d5887f5bec7e7e5120317e17e89f7d809bfb
  | 7, 4 => 0xd6950074d62d35d8d503f40fd4876499d33acc35d1e36423d1cf2b62d160a645d100744ad0acc847cf3ca80ccecfcd40ce7fd506ce6c23d6ce52c4face060c30cd96d6cdcd39c9f0cd02aab6cce2aacdcb3a316acaea9644ca4ed952ca3a6bcec9ea7394c9a0fae6c7c55438c57b2755c2d46b3ec203e708c1ba8ce1c13b0927c12e99ffc0049087bf55ea1abc0693bebaa62ab4ba91efa4ba896e2fb9e3b15eb9ac9224b7f6a156b7eab974b6e4533cb6945b02b5e349fcb5b5bc32b4ae3198b49b635db41bdfa3b1391e7cb066581eaf7e52acaf19960baeadce76ae7f34a8ae64744fae36bc5dae051815adfc96a0add8816dac656c7fa9e72701a928e4a3
  | 7, 5 => 0xfe66fc6bfd9f3052fc6db732fb6ff64ffb679e49fb17a60ff9818a2df96e2178f93d6d4cf7c77553f7af5776f760da4af75132b1f65e095df62828bdf5ee16f0f53a7fdff4aa769af414322bf2efeed5f1063df3f0c4dbcff0bec9aaefcc13b4efbcd746ef882dceef362d54eea19148ee32119cecfb3426ec4ef7f4ec2a0a81eb523aecea902df2ea290f74ea15b027ea0d2eb2e95dcf15e8fd6d48e8d692d6e88e01bae7c60b1de73aa1c6e63a9919e5514195e5397cb5e4568cdce402e0d9e39fa026e214b9b9e201eb39e1c530a3e05b7550dec5635dde666465de17f42addad7359dda4f1e4db2a61e6d96ae784d8d3f1efd8534a6bd8344ba8d7376358
  | 7, 6 => 0xffbd0d8efed8b612fe96cb13
  | 8, 0 => 0xea902df2e39fa026e269044ad7376358d5d7a2ceceef2316c3e14ac6b98e8086b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb962f72036599be9b2569c8b90564c93562c356191258c480e2583c69920b0149c1f16380d1e29e5df14e17f6b0d59fc0a0ab33ff309e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e00f0f5a5af0f0f0f0eaffaaaa003f003fff00ff00f0f0a5a5eeeeeeee
  | 0, 1 => 0xe1e1e1e1ffc0ffc00f0f0f0feeffaaaaff0fff0aefefaaaaffffaaaaff0fff00
  | 0, 2 => 0xeeeeaaaa00001111ccccc8c8aaffaafffcfcececf0f0a0a015151515cfcf8a8a
  | 0, 3 => 0xaaaaaaaa33333333ffe0ffe0f0f00000ffff0000f0f0e0e0efefeeeeeaeaeaea
  | 0, 4 => 0xcccc333310101010e0e0e4e41111111100005555cfcfcfcf1f1f1f1ff0f00f0f
  | 0, 5 => 0xf0f0f0e0eeeaeeeac0c0c0c0fffff0f0eeeeeaeaccccccccfffffafa00ff00ff
  | 0, 6 => 0xf0c0f0c000110055efef0000ffffcccceee0eee0ffffeeeefcfcccccffefffaa
  | 0, 7 => 0xf0f0c0c0efefefefcccc9999ffccff88f0f0f5f5fcfcfcfc10105555fff0fff0
  | 0, 8 => 0xfafaaaaaffaaffaaffeaffeafefeaaaac3c3c3c30000ffff3f3f3f3ffefeeeee
  | 0, 9 => 0xffffffeefff0aaa030303030ffffbabaaabfaabff00ff00fccc0ccc0ffffe0e0
  | 0, 10 => 0xffcfffcf00005050fefefefeeeeee0e0eeeeefefffeeffaaffcfff00ffffff00
  | 0, 11 => 0xffeeff0000150015eeaaeeee01010101001f001fc0ff0000f0f0f0a00f0f0000
  | 0, 12 => 0xcccc8888cfcf0000ffffffaaffeeaaaaeeefaaaacccfcccf0f0f0e0effccffcc
  | 0, 13 => 0x555555551111555500003333ffffc0c0000f000ffcfca8a8ffccaa880f0f5f5f
  | 0, 14 => 0x111110100c0c0c0cfff0ffa0cc33cc33f0f0f1f1fffefffef000f500fcfc0000
  | 0, 15 => 0xf0f1f1fccccc0c003030303fefe0000afafaaaaffffeaeaffffcfcf05055555
  | 1, 0 => 0xeeee1111ee00ee44eaeaeeee0f0f0a0a11101110ffccff00cccccfcfff0fff0f
  | 1, 1 => 0x505ffeeffeeefefccccafafafafccff0000fffffffa0e0e0e0ef0e0f0e0
  | 1, 2 => 0xcfcfcccc00330077cccc1111ffffafafbabababaeeefeeef00550055cdcdcdcd
  | 1, 3 => 0xcfcf32323232aaaaffffaaaaafaf0f0f0c0cffff0f0fababababfffcfffc
  | 1, 4 => 0x33303330f000f00033333030ffff3000b0b0b0b0333f333fffff0f0011110000
  | 1, 5 => 0xafaaafaa0f000f003030ffff33323332ffff303033003300ff30ff3030003000
  | 1, 6 => 0xfefefafaff000000cccc0000cccf0000c8c8c8c8f3f3f0f0cccccdcdbbbbbbbb
  | 1, 7 => 0xffff323233333232bbbbaaaaffcf0000c0ffc0fffcccfcccffff3300cfc0cfc0
  | 1, 8 => 0xeeee0000c0c0cfcf5050555500000f0fcdcd0000ccc8ccc80000f0f0a0a0f0f0
  | 1, 9 => 0xffff101033333f3f30300000fc00fc000f3f0f3fffafff0000330033eeeeffff
  | 1, 10 => 0xfffffefeccccddddaeaeaeaefffffff037373737bbbbb0b0ffafffaaff00ff55
  | 1, 11 => 0xffccffc0fefef0f045454545aaafaaaf0011001133332222ff0f0f0f00004444
  | 1, 12 => 0xffff333033330000ffffb0b0ffc8ffc8cf00cf00ffffffccc5c5c5c5afaf0000
  | 1, 13 => 0xbbb0bbb033333330aa8aaa8a00000055cfcfcece30333033aaaafafafafafafa
  | 1, 14 => 0xfffafffabfbfbfbfaabbaabbcfcccfcc33303030f3f0f3f0ccffccffcccfcfcf
  | 1, 15 => 0x4f4f4f4fcc00cc00fcfcf0f03a3a3a3aaaaaeeeeccc0c0c00f0c0f0c3f303f30
  | 2, 0 => 0xcccccccfffff0030cacacacacc00cc44bbbabbba303033333f333f33aabaaaba
  | 2, 1 => 0xfffffcfcc0cfc0cfcfcfc0c03f3f3333cccdcccdbbbbbabaccccccc03f3f3030
  | 2, 2 => 0xf0f0fcfcfff0f0f0ffff0c0cccccfcfcf0f0f0c0ffffffc0fcfcf8f8c0c0c4c4
  | 2, 3 => 0xccccfff0ffc000fc00fc030f030fcfcf0f0ffac8fac8ff03ff0300cc00cc
  | 2, 4 => 0xccfcccfc0000000fffffff0ff0fcf0fc00f000f0ffff0033ffff050500000303
  | 2, 5 => 0xffcccccc000000330000fcfcffff030305050505cccc0c0cff05ff05fffff0c0
  | 2, 6 => 0xfffaffaa0005000503030f0fcf0fcf0fffccf0c0ffafffaf0000fafa0000eeee
  | 2, 7 => 0x30003f0f3f0f3fffffffcfcf0fcf0000f0f0fff00ff0f00003030fafa0000
  | 2, 8 => 0x8c8c8c8c03330333faeafaeaff0cff0cfafaeaeafffcfcfc00300030ffff000f
  | 2, 9 => 0xcc0ccc0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x407081824040f3070281a6050600cc120b03980814073048200e60200018c0a0401980802003
  | 4, 0, 0 => 0x10144a2340101414004010901a23404888280d404808420d4010803e1e404874380740d80834174048080a19404838300d4010142e164048142a1440480826074048082411404838000d4048200a004
  | 4, 0, 1 => 0x18028540d40d8082411404814562840482c0a0040481430034048085e004048085c0d404848302840701400234010405a1f416008242b4050a81a284148480028404814000340109c3e0d4048080a264
  | 4, 0, 2 => 0x480876074048e85a14401088720d4048e06e0041a008140d404814003640480834184010d40e1f41a008341740487424074010144223404808660d40480834004190082e0d404808620740701430234
  | 4, 0, 3 => 0x1014662340110c3e42401028440d40d848302840101c1a2340481428414010145c234048088007414808242b404808242b4048087e074010f81a234010f8200d4010147a1f4048f0000d41a0142e364
  | 4, 0, 4 => 0xd808242b4278080a174049380407404814284d4260080a26416008241840d8748e0741e0140023404814544b404808342440d928921f4240088e07423028440d4048e03a07404914241840480888074
  | 4, 0, 5 => 0x1028540d4010ec005640d91424184011540e23404808a80d40d8088807404808320d4048080a534279180a174010147c0a4279480a1742881414224010ec30234010a8720d404820000d42800824184
  | 4, 0, 6 => 0x48080e5c404814005b40482c000d4029683e034048083407404808b21840d814304b4010805a1f423028540d4048084c0d41480824184048080e5842b8080a0a401028000d404874000d4048480e284
  | 4, 0, 7 => 0x48147c284010680023401014c662404808220d404808006140d90c3e28430008140d40497c000d4010144c23414808242440e8140023404814305e40d9283e1e401014144d401014ba23401014a8234
  | 4, 0, 8 => 0x48740e0d414808006841480824074010f8140d428828440d4010142223419014ce144048601a284150501a234048080e2242f81400234010ec0e234160088e0740101ccc1f4010e80e234329900a004
  | 4, 0, 9 => 0xd808866f401080546f4048901a2840286050234048140e5b401014dc6d4360082418404808560d4048080e6b404808d40742b808140d4281a40a00404808861f404808b20740480830684048485a144
  | 4, 0, 10 => 0xd808306840102844764010289a0d4049d404074260080a0040d9d03e0d404808e60040e8140e23404914300d4230142e6d4049c804074290142e6d4029c40023419008341740d8081e1f404808e0074
  | 4, 0, 11 => 0x23080541f4048080a3e4028905023404868541440481442284048503c0d401014562343c8080a0a40d8080e78401080001f401028442d401048302340480838214048080a77428828540d43280824184
  | 4, 0, 12 => 0x1a0082e0d41a008dc0d401004541f40481c1a28401080fc1f43d008241840483824184048080e7d404808f80740d8080e7b42281430234048f81a2843d0082400404838240040d9285a1f40d918861f4
  | 4, 0, 13 => 0x10700e23404808242e404a08000d4048080e684048e0c00741a1182e0d4010142e8141a1482e0d401081021f4028503c23404a000407404948000d4190142e284260080a244048082421404808007f4
  | 4, 0, 14 => 0x105c1a6d41801414224049540e28400034502342901400234010150c234010150a234048e0042140282844284010283c0d40d838241840281c50234048082433401014001040480830844048080a834
  | 4, 0, 15 => 0x481444144010144e6f4048080e8c402a2c3e03445008240040d808242e4010480e234048087c894048e11000414848541444101400234010a83e064010150e1f43280824074048087c0740d8088e214
  | 4, 1, 0 => 0x1064140d401048008f432a380a1740480824544048e11c074048b4280d4230144e1f4071983e0d4048144c284329a40a0041c0080e2343d00824074048087c0d4048091a0d43c808140d404814a8284
  | 4, 1, 1 => 0x4a0080084401014142240480876184048145a4b4010147c234010147c104048e80e284048080e84404874240040d815261440d9180e8c4048080a92401014443941a0142e91404868002840101414904
  | 4, 1, 2 => 0x10285a0d418028440d40d928c41f4010601a23404a60040742301414224050881a284010292e0d40481422284048083417401000200d40104830424028b4282340d8200e1f40481400964010152a1f4
  | 5, 0, 0 => 0x4808001e06aa68042d0f961436054087c50a0e1687c1a425048080a8c0f28240405152654121b2281430a09010a83e6150d8080a220fa824c80202801436050a87c50a1b01048302d50d838921f06a86c041f130354362a0f83406a021a8883e0d5
  | 5, 0, 1 => 0xd814001f2da808342a0f88d404810f83484a02112743e0d5048080a2a4e28083e1e0688d48c050f93484a00048080a54401028cc2a06a86c04220fa6d48c052487c84a0e028a8de4250d814541f2da86c162a0f835412020d00054a1b010680e1f5
  | 5, 0, 2 => 0x48e85a1f142824042d0fa1154202028b43ea29048080a185048080a245028b0042a0f9a1404051107d3ea1b23014441f50d8883e0d14286c04070f971404550280046a020f8901a4250d808880500286c042d37835436050fa7850a1b0125c3e0d5
  | 5, 0, 3 => 0xd8143ea7142940120202891436021d10c3ea1b530b43e6b5281800a670fa82404050fa95412050900050a00048740a00416008381f26aa9004050f935404055187c84a0202888cc6f50d814541f2f286c041f51035458090101448a1b01048fc1f5
  | 5, 0, 4 => 0xda080a220fa809601f0690943660152bc1aa1b400b43eae5048140067142808441f5683543602090543ea1b010143eac50d8e14c1f51286c0a180f9794120202800b0a00048080a264558080a1f55286d52050faa1436464b87c1aa1b070485a1f5
  | 5, 0, 5 => 0x1014c4b40fa82404050d001436023d8781aa055987c50425010147c350fa8080a223307d436025907c9aa1b1d0b4de2850d97c541f06a86d002a5783543698531243ea051687c064250d8080ab10fa8240a1f208a141c050007c84a1b010b43e0d5
  | 5, 0, 6 => 0x48080a002e293004054987d49e4602ad43ea02028003c23504808740503a9401260028014042a4603446a1b230f9180d50d808541f30a86c8c050fab143602029bd4aa0e028603e425048080a370028240405120994040a110a81aa1b2f8003e0d5
  | 5, 0, 7 => 0x5c8083e1e06a86c04b80f83540009010e80e84602888cc1f5111983e0d14282404b702801404050f88484a1b028a918915282d80a1f26a86c04370f9354121b0281c50a024b9983e0d50d8083e1106a86c04050026540009010680081b010003e615
  | 5, 0, 8 => 0xd9180a8c0f286c8c051526541205000a046a2c01080541f50d8147c1f1428a412020289143602028017aa2c01014546e5010d4541f06a824043a00035436053790450abc01014441f514808541f34286d762d0f835436385d0b43ea09010a93a0d5
  | 5, 0, 9 => 0x36008242a0fa86c8c05152714043e0f83484a09010483e4150d8080a1f52a8c812051505145802028002ea09010143ebe50d8e06e490fa8243600068a1556020f8781aa021a8003e0d50486ca4050028d004b70285d436021687d08a0901014c41f5
  | 5, 0, 10 => 0x24541406a02404131687d404051507d3ea0202828440d5010145c1f212afc04050f879436050019c50a9a010a8f60d5161180a17152800125f02801058520285c54a02330b43e0d5048080a810fa8240a2a0a0354a069028a83ea090287c9a285
  | 5, 0, 11 => 0x8142206a02436020901d458020e1bc3ca09010883e0d50d8080aaf0f286c04050b8894360202988dea2c048080a07500024040508a06c8c050fa9540405330a8dea1b0287c8228504874040503a8080a2a6008d412050c0a850a020387c1a425
  | 5, 0, 12 => 0x48080a1f53a8145a6f141094360202a04dea021507d5a0d504808341f0f28b0120200035436053793450a50048080a0750101520c30fa86c301f068a14041f2083484a020285c3e6d501014661f2129180ac20f90943602038883ea090101400c15
  | 5, 0, 13 => 0xd8080a620fa93004051507d452020900054a1b028005023504808e62a0fa808382d0fb11452020285c54a0901014381850480824490fa9401202000354043a0280046a9a010883e5850d808441f44a82470020900140a711507c46a1f0f03450425
  | 5, 0, 14 => 0x48082418152a8404051107d404054e87c9aa1b010157a2450d8080ac60fa80876050008d458022381400a1b010143ebe5160080a0033a86c3a070f83545202028002ea1b010a98a0d50d808446f06aa9004050f87940405001983ea34048080a185
  | 5, 0, 15 => 0xd9180a620fa86d942a0f835436620f83450a1b029d03ec950491404050c28080ac80008d43602029bd4ea1b01015021f5330a83e0d14294004050019d436050f93450a0202b20542351900834c70fa8b0382a0fa45436020907c82a1b3f07c1a285
  | 5, 1, 0 => 0x486c700203a86c702a0fb2d412050009050a29048080a075010156024212808441f3b1094041f2683484a022487c1a4250d808262d0fa824040500089412051509050a00048143028416118381f0f286c04070f9ad40005150504689a04014541f5
  | 5, 1, 1 => 0x10885a1f21286c8a2a0f835404550387c84a46028a9184250d808327b06a8080a1f569354361f1203450a1b23015021f504809181e06a86c0a070f96d436021107c1aa1b400883eae50d808561f06a8080a220f88d556051507c50a0202888201f5
  | 5, 1, 2 => 0x1014142a06a86c04050fa9d452020284800a00048740a0740d808e0070faa68042a37961436020d07c3ca7a01048541f50d815461f1428241c121507d556020287d9aa6c048080a0050d8e1982d0fa8b004050008d436024987c1aa2904808000d5
  | 5, 1, 3 => 0xd80824490fa82404050906140422331bc1aa0901014382450d9c804070faa84042d0f8354120200034eca1b0f8781a915010883e0d4fa8d004660f835436461107c1aa5001014002350d8e14c220fa824043b1687d464020d19c3ea94048080a005
  | 5, 1, 4 => 0x680080a0011a86c04730007d436381b87c3ca09010145a8c516008241f0f2808242d0f90959e020287c4ca0901014b2005148080a0033a86c041f6703543602398a83ea34048080a24500008142a06a0005202090010d8090101430a1b228603e0d5
  | 5, 1, 5 => 0x70a83e0d21286c0405111ed400090101456809010001a5850486c04051f286c04120c0a94120202800d6a09011a80a00504808541f3fa824040016835436460287d4ea0901014006d50002404120c206da22a0f835436b00f83450a5004a380a005
  | 5, 1, 6 => 0xd9440a220fa86c281f0f0354360202b483ea021f0d43e0d501088cc1f06aa6804000f961464090106800a09010605a0d5000240a2414206d04220f835436020e07c42a09028a8281e5048080a0064a86c04050f9dd4042d0f83446a340105c3e0d5
  | 5, 1, 7 => 0x494804050028a404050008d4ca090101430a090101400d65048083807152a688c2a0f961404052a07c84a45028b43e4250d8080a3e0fa824047002801468026387c1aa09010a9aa0d56a008242a0fa86c041f69835436020280126a1b0287c42285
  | 5, 1, 8 => 0x10156a6f36aaf004220f8355560202a4c3ea09010143e4d50006c0a740fa0740a2a0f909412020286046a09011f83e0d50d838242a0fa91844660f8354362a4603522a09390080a00504808380003a825042a0f83555602028883ea00049140a184
  | 5, 1, 9 => 0xd8080a120c28240a00038a143605002c050a2c0105c540d5048080a121228080a101507d43646460781aa093a8080a005011bc3c0d2128740a000f9094363e0f83450a091c0080a185048140e2a14282436020c035436021d8b43ead7048080a005
  | 5, 1, 10 => 0xd9800a740fa800360209061004056b07db0a09000a81a2850d81c3e0d14282404150f83540405000b446a020287c4c4250d8083ea506a814541f01909412051523050a1b0101c3e7d50d808f8070fa8a404120f87943602169ec1aa09070b43e0d5
  | 5, 1, 11 => 0xd808fc6f06a86c04000f9fd464053387c50a1b290a83e0d5000240a140f206c0447028614360e028883ea1b410a8de0d51507c1a2811a8d004670f8354a0d9028a83ea1b01014007850d808d40500286c042a0f9fd458020e1503ea090101400565
  | 5, 1, 12 => 0x28883e28212808342a0f90941202028700ea1b012bc3c0d50d8082e2206a8240405003694a205111983ea1b400080e1f50107c3c0d21286c8c0516a3140466151bc1aa1b0f9041a2850d8080a6f26a9e8120202801404050c0b446a021507c1a9f5
  | 5, 1, 13 => 0x329800a670fa80012020e01d064020d2d43eaab01014546f50d8e0c0070fa8a83e0d489094f4090101430a020d0003e425048080a2a6e28d012020281d404051f1983ea1b152ec3e0d50d8203e1e06a86c1c2d378354123a028a828a090101400db5
  | 5, 1, 14 => 0x1014fc1f11a8d0120200035470371507c84a1b01014007b5048485a1f1429183e1e06909436020287dbaa1b531883e6b504808240003a86c0a490fb25412020e0001aa4602ad43e6d541014541f11a80874070f9094ca090101448a09010480e2a5
  | 5, 1, 15 => 0x48080a3e1128001205038a10121b010901aa090105c540d5048080a003ea86c04050c08d412023e01400a1b410003e0d5190240a0014282404051208d41202090a918a09028b43e03504809bc05002808549d0688d51402090a83ea1b0101526245
  | 5, 2, 0 => 0x50808441f06a8001252028010041c151bd88a5701014cc1f516008382d37a80800660f835436023107c1aa1b010145aaf5070145a1f11a86c8c2a6a835412050003450a09010002e0d5000d0040537206dbe2a0f835412380101448a1b010143e835
  | 5, 2, 1 => 0xd8156024142994126002801436220f9d850a1b0f9341a2850d8082a1f06a86c921f068a15c4020299c3ead4048080a0050d918fc1f06a8085a1f3e9094360202b843eaab01014541f50480854e006a8001200068a100a00150a046a02028543e235
  | 5, 2, 2 => 0x48080a2246286c70a63107d436380107c42a09400080a0050d8088e051228b43e0d14109436e45987c1aa1b2b815c61f5558080a1f52a86c04810f83548c661507c1aaab01014001f5048098e2a06a824041a1687d404050f9353ea1b230143e4d5
  | 5, 2, 3 => 0xd8885a1f142824706002801436550387c50aa140014541f50486c1c05002824d2020280141202000881aa09300080a185000d08c050ba06c0a2d3780d534081507c1aae501015461f5010143e11212af0042a0f835412020031c1aa001a1480a174
  | 5, 2, 4 => 0x230a9180d2128247002038a9436021f01c3ea1b028883e9150486c1c050c280012820280106409010142ea34012d4de0d5738080a2a0fa8240405003994120202800d0aab23014541f5048080a1203a86c041f4f035404220f83446a02110403e0d5
  | 5, 2, 5 => 0x4a024040006a99404050005d43638440a83ea1b0107d4e0d5282d83e1e06a8d004050008d436df3f07c1aa6534814541f571024040500282404120003541238010000ea020e0003ec4501014380011a8d004e80285d4128e010142ea000480824074
  | 5, 2, 6 => 0x4808006706a8080a000b88d41202028a9d2a1b2301454dc50d8082e2a06a86c043e0fa25436020289046a1b1c220001f5010142e2a11a93004050f935458460e0b43ea1b010a8dc0d50486c040510a86c1c055d87d436121687c50a02029983e4d5
  | 5, 2, 7 => 0x487c3c0d142809661f06909490020e0003ea0002800502340daa40a1f552808242a0fa3d436385307d4ea09010b5180d50d8088e0003a920041c1507d4ca460285c54a090107c820d50d808001706a994a4050b8a9436022381c54a460e0a83ec45
  | 5, 2, 8 => 0x558143e4d14286c043f1107d45209028a828a02028018e2350d808342d0fa86c0a220a07d412550280050a1b2305c540d530008cc1f06a814301f1410943602111ec1aa090d0a83e285010158e2a11a86ca417150354ca09010140ea090d8087c0d5
  | 5, 2, 9 => 0xd981c61f06a82470020281d4ca09010001aa09010147c0050486c040706a86cd20202801436052a07c50a8a048080a0050d8b43e0d48a8243602028b9468465a87c1aa09300080a245048080a0711a82404051f0a94040540ad43ea00010142e6d4
  | 5, 2, 10 => 0x1015201f212808242a0fb114121b0101466a00048e0040741906c04050ba82404000688d436021f07c1aa1b012343e0d5010e85a1f11a86c70371687d43602379041aa65010142400516008242d0fa86ca2220f8354041c3f07d88a1b0107dd40d5
  | 5, 2, 11 => 0xd8088e0503a8240a2a16851436d1151ec1aa6501014006754a008541f4228b0120202951404050900046a1b378781a28528008242d0faaac04220f83541238010001aa0901015d61f50e8140e1f21286c8c051123140405111bc84a09010a8f60d5
  | 5, 2, 12 => 0xda38a4050ba86c0400338354001b0111c0e80202800ce23501040541f06a80838810fb11436050f89850a1b01014861f501014402a0fa82404220f9d9412020f9341aa09028a83e965558080a1f73282404490f83540405050883ea021d8b43e235
  | 5, 2, 13 => 0x486c78050028080a2b0f9094f409010140ea09010885a1f50d8e11c070fa86c04430f9f5412050007850a1b471180a175048a9180d1428240418150354001b0110c3e81b0111c000d500008402a0fa06c5a140f8354120202801d8a020287c82235
  | 5, 2, 14 => 0x558080a1f5428080a930f9095ce020287d4ea45028a83e4250d868541f1428080a1f0f27d4360e1107c1aa1b0101444ed50d8200a220fa8143e24141094361f0f03450a506c8a83e0d50d8080a2257a8080a220f90940a1f0f0a046a024e87c3c0d5
  | 5, 2, 15 => 0x28888cc1f06a86c8c2d460354ca020280046a02169bc1a4250d8080a0711a86c8c1f208354129a0101400a025a87c1a6d50d8e14c1f20a86c04054907d43602111bceca1b011bc9a0d50d8143ea21428001202028f903602249bc1aa1b0d0003e285
  | 5, 3, 0 => 0x678080a000fa86d4c490f9ad404050035846a1b010885a6f50d8080aef0fa9140a180f90959e02028a83ea1b010143eee516048541f1428087c660f83545202090b43ea050f8792242523014441f2128883e0d141094363a0387c50a1b0101414225
  | 5, 3, 1 => 0x1600838220fa8c812020286140ab00f8a084a1b028b4961f5190d004050ba8080a9d0f08d41202028009aa1b01015d61f50486c045503a82404050023d458020e0ac3ea1b010a8f60d51c0080a0011a8241c2a0f8354ca094701400a1b010001a235
  | 5, 3, 2 => 0xd814fc1f48a824c0020281d412021f0881aa4c010143e1e504808d42d0fa86c1c057887d436020f9341aa0901014300d51a0080a1706a86c04057807d404050f93446a02029243e235000240a2d0a202404005a83543602001ec1aa09011645a1f5
  | 5, 3, 3 => 0x4808542406a95c04660f83540009010601a80901068ce1f501014302a11a86d30cc1687d436081687c1aa001a0082e0d40d918547b06aae4042a0f835404050008db0a1b288a83e0d50d8085aaf06a86c5a1f3e8a14042d0f83484a091c2380a005
  | 5, 3, 4 => 0xd8080a1f79a86c04f20f935436461107ceca1b2307c9a0d50da6004070fa86c8c490f8354360e151bc1aa1b04014546f50d8e14c1f26a8080a0011959556021507c1aa0930008000d504808002406a8241c0202801436050f84450a1b01014308c5
  | 5, 3, 5 => 0xd809461f06aa85002a0f8354546f068a084a1b013d03e0d5558143e1e1428080a0a111994120e0101430aa1300a83e0d5048e80a0014282404050021141202112301aa461687c1a42504a00040006a86caee30f835404056387c2ca090101400c45
  | 5, 3, 6 => 0xdbdd102a0fa824042f1507d490090101400a0e028a83e2350d809ec1f06a86c441f06a454742d0f8a084aab01014de4d5048080a182129416c051107d436021b8883ea29090a83e2855f8080a2a0fa8240a2a0f80d43646110b43ea090101454f55
  | 5, 3, 7 => 0x678080a1f12286c5a1f0680d4128e0101448a02111983e765011983e4d06a86c1c000f835436022c8b43ea1b04014001f50281c3e282128080a005a88d4120b028a83ea32048080a245010143ea521286c1c2a0f835436020287df0a090d8080a545
  | 5, 3, 8 => 0x7c1a2821286c0a2a3780d4360e0c07c1aa1b0285c549150486c3a0500286d661f068a1404053f1bc84a65470156a1f50d808d42d0fa8240a220f8a1412020d0a83ea51330a83e0d501014ce1f0b2920041c0387d572020287c9aa0901014480d5
  | 5, 3, 9 => 0x300080a0011a86c04fa0f835436021107df2a2c04814002851a0156a1f48a86c8c591687d404050009046a1b01068ce1f501088cc2d0fa86c04050c87d556020287c9aa0004808480d401014542411a82530020280140a1f208a084a000101430234
  | 5, 3, 10 => 0xd8145a1f2f2824043e1503541202028f918a320131c3e0d516008381f52a9416c2d0f835436220a07c1aa1b0107c420d54d0083e1e2c282470371507d4361d0e01c3ea02028a9f62350486c04051328240405440014f202029983ea0e028b4de425
  | 5, 3, 11 => 0x10146a220fa8b0041c3f1bd412020289084a2c01070301f5508080a1f0f2824043e0003543605111bc50a0901014001650d815201f14286c942a0f9ad41238010145ca091e0a83e0d50d8080a1f7e286c04054b9bd556460287c9aa090284854145
  | 5, 3, 12 => 0x4808000706a86c040058035412380101466a1b23089180d501088de0d21286c0abb0f80d4121b0106800a1b028003e0350d980921f06a8080a620f909412021687cfaa09028a8ce145048080e2a06a86c0405003d5436020287c4ca00048380a004
  | 5, 3, 13 => 0x1028441f06a86c16051507d48c053f07c84a1b010bc001f50d8085c1f06a800120e028610121b010e80ea1b1c0dc546f504808260500286c6e2a0f9ad4363a1687d22a1b010bc541f50d809841f06a8245a1f068a1436a60f878d6a09013ac3e0d5
  | 5, 3, 14 => 0xda606efe0fa86c041a1507d40405153a446a1b0107c3c0d504808000d44a86c0a2b0f8a1458090104800a1b4007c3cae501015021f2128080a224e87d412027e81400a091e0080a0050480834b50fa86c0a180f80d43646028a9eaa050f93450425
  | 5, 3, 15 => 0xd8085a6f3ea8080a1f4f109436054987c50a2904814002850d8080a2a80286c04330f83543646178a83ea1b233083e0d5000080a2411a06c04050fbfd436021881c3eabf010143e9e500024040510a0c804670f83543638250a83ea1b028883e285
  | 5, 4, 0 => 0x19024040503a86c70371507d436020d0603ea1b01089da0d504814541411a86c10220f835412021687cd0a1b169bc1a28516024040515a86c041f8083543602112bc1aa09010147c0d50d814541f1b2808441f06909412022a81448a1b0287c82915
  | 5, 4, 1 => 0xd8143ece14286c04058187d404050fa9c84a09010140e0d504a68040006a824360202845478051507c46a09470080a07501014441f56a824042a46211458460e1f83ea1b1d0b4281f500024043e06a06c70370007d436020fc081aa00010144e1f4
  | 5, 4, 2 => 0x4814002d1429b004121687d40405038a846aab01014de1e501016081f11a8001202028b903680028a95ea3204808000d51c0080e1f2128b0041c0f89148c220f83484a020285c54c451600838810fa86c040a11035404201507d88a1b1e0a83e0d5
  | 5, 4, 3 => 0xd8b43e0d14286c04400387d404051523046a1b230147c8c50d809d61f06a86dc82a0f835404055a87c2ca051687c5023504820541f06a8085a9d0f835404050001c46a1b010fc0e1f504a38040006a8080a0a110a9436028287c1aa00048080e0d4
  | 5, 4, 4 => 0xd80a121f06a86c04055c07d43602580901aa05111983e285148240412002808cc1f0f035412021881400a1b010143f08501000540d11a86c0a140f9054360202c1c3ea00048080a33404814302d142c1804051507d40032010142e8021d0b4de425
  | 5, 4, 5 => 0x14824040515a8080a6f20909436380e81c3ea1b040a8de0d50d8080b0a0fa800364a1507d036020c2301aa02028d4001f5010ec541f2b28b004123f07d412020281c84a051687d224250d8143ed314286c8c2d0f9f5436050f93522a1b02928541f5
  | 5, 4, 6 => 0xdbf83e0d64a814de1e1410941202090005aa090d8143028504808000d212824040006a114040a1507c1aa65010485a1f50d8085a1f342800123c02801036020d07c48a02028f83e425010145a9d11a8240a7e0f8a1412021d81400a09010e80a185
  | 5, 4, 7 => 0x10703e1e6229416c220f835436050fa9450a320101400235048080a3f002b9c04050f879404121687c46a9a01014547b50d808548c422aac8c050f87949009010140ea1b028a8961f5048080ac80028081422330354360202c2c3ea9a010a83e845
  | 5, 4, 8 => 0xd815e21f01a86c042a768354364602c2c3ea09011540a0751a014ce1f1428080a000688d51c020280046a0001014142240d814281f26a918742d0f90941202028883ea4f01014ce1f5048142a1f14280004050388d012022001400a0901048302d5
  | 5, 4, 9 => 0x10603e0d21286c040a15035412220f83450a290d8082400500024045503a024044402801412024b87c1aa00010001a234190096a1f06a86c10000f835412020280140a09058a83e0d50d814fc6f142824361d0281d4121d0101400a1b0107e180d5
  | 5, 4, 10 => 0xd808a81f06a86c8a2d0f8354121b0104830a1b010643e0d50d8080a93132aac041f26835458020e01c3ea460287c824251602404050c286c04052987d468020d2d43ea02029bc9a42501014926f21282404123f07d436028687c1aa0901154000d5
  | 5, 4, 11 => 0x486c0a241428080b100f88d61e090101400a09680080a0051a0240a00142824043a028914a0090101430a7a010485a1f50486c040515a8241c121687d4f2023307c1aa4f048080a0050d8080a2237a86c04054807d4360202c383ea1b0285c54365
  | 5, 4, 12 => 0x878d004050ba808fc1f06909412028881400a1b111bc1a28504938040500282404055887d41202028004ca1b029883e2850d874001f06a8240a000b8a145202090543ea1b0125cde0d5048087c8c06a82404120a87d41202028a84ca1b0e8a83e0d5
  | 5, 4, 13 => 0x80a1f26909436020387cb0aa10107c3c0d5
  | 6, 0, 0 => 0x16008382a0fb1183602028896a1f61a06c04220f8358f40901014541f60006c04051587d436020007c1a5860101444661507d8121b01014002360d8080a2a0fb25836021d014de1e68906c04051687d836020e0883e0d60d8080a000f9ad836f7230145a1f60498004053387d83602000b43e0d6
  | 6, 0, 1 => 0x1906c041a0007d8360202a5c3e0d60d808302d0f83583646028a83e6d60006c0a1f120a14581b07014541f6048080a2a0fb6983602028883e7d60483804051687d8121b1c0080a0061906c041a1507d83605150503e1e60d808742d0f8a18001b01014441f50d8080a000fb258364602964541f6
  | 6, 0, 2 => 0xd8086e2a0f8358121b010143e4d60006c04054987d40029048080a0050d809d0054807d836051107c1a2860486c04052487d836022a815661f60d9180a2a0f9ad8001b22814541f50d918542d0f835836025307c3c0d6011540a2a0f9098362a0f834506b60d8e14c2a1687d83602028b4de0d6
  | 6, 0, 3 => 0x6c042d378354001b0125c3e0d52806cc02a0f83583646028a83ec962806c1c051507d85809010143e1e60d8080b141507d81202028b43e4260d8e00a2a0fb258360202c4c541f60d8380a2a0f80d80455028003e4264c0080a2a0f909836461507c1a5860d8083e1e268358a0b6028a83e0d6
  | 6, 0, 4 => 0xd9c804051507d86809010a83e0d60d80838071507da2a1b010a83e0d62806d002a0f8359341b010145a1f60486c04050c0a98001b0287c3c9150d98004051107d8001b23014441f5001416c2a0f8354360238014001f60d80854d50f8358001b1107c1a28504808382a0f8358360202b58541f6
  | 6, 0, 5 => 0xd9d404051507d812051507c1a2860dc5804050f8799ae1b01014541f61906c04051687d8367201014001f6048080a2a0f9f5836020e0000e1f60da0004051107d836020287c82286148080a2a5a87d86409028a83e2860006c8a050c07d4366002bf83e0d601014546f0f1098a009010143e1e6
  | 6, 0, 6 => 0x380a2a0f909436050001c3e2860d809d0051107d8365223014541f60d8e0541f068a18363801014301f60d8140e2a0f8a18000901014002d50d8080a2d0f8358368e010145a1f66b86c04050007d8363a028a83e9160006cc0fe0f8354001b02ac03e2850d8380405169bd83602028a83ea56
  | 6, 0, 7 => 0x230080a1f0f1098ca0930014541f60d8080a620f9ad8001b010b43e0d51c0080a1f0f10983605152303e2860d808541f06be59a80901014541f60d91874050f879836020f8781a4261606c04053787983602028b4de42600024541f068a140002028b43e2350d9c88c051507d80034010142e1f5
  | 6, 0, 8 => 0x4808442a0f83583646028b43e0d60d8080a220fab98000202888cc1f50da388c051687d8363802a985a1f60daa404050f9358a01b01014de1e61a06c042a3783580517028a83e42604a0004051507d836001507c1a2860d80974051687d8000901014302d50d808382a3783583602028a83e566
  | 6, 0, 9 => 0xd8a83e0d1446183602028a83edb60d980042d0f8358001b230b43e0d50d8080a2a0fb6981202028a83e6860006c70a61687d43605151bc1a286048e0c0051507d804050007c3c4260006c0a140f8794f41b01014541f60d8080a2a379f58042a4607c1a4260486c1c051507d8126901014541f6
  | 6, 0, 10 => 0xd8e80a2d0f8a18001b151bc1a28523014541f0f109836020287c9a2860d8e80a2a0a07d83602330a83e0d60da00042d0f8358364601014fc1f60d8080a000fb6d85209010143e1e60d8080a2d0fb118120202870002a60002504051507d43602028700e1f60d8e004053f07d836021507c1ac16
  | 6, 0, 11 => 0x1a0080a2a0f88d9341b028a83e286000243602028614371901014541f6558080a1f0f1359c40901014541f604808242a0f8358363801014c41f601014382a0f88d8f41b01014301f66a06c0405151bd83602028a9b81f61606c04050f8798000901014fc1f51a0240405000a98681b010140e1f6
  | 6, 0, 12 => 0xd8080a621507d83602740b43e0d60486c040500091836020e0003e0d6000b004050b8a94001b1d0b43e2851a06c042a0f8358360e230145a1f61606c0a2a0fa45836028d014541f64a024042a0f8358368001014546f6000080a6f0f10943638070145a1f60006c041c0387d4121b0101454246
  | 6, 0, 13 => 0x480854670f83583660028a83e6b60d809bc050007d83698010dc541f601014549d0f83583638029243e2860d8080a2a0f9f58681b010003e0d60d808442a378359561b01014541f61906c0a2a0f8a18360202c6c541f60486cc002028018ca4602870541f60d9180a2a0fb6d80009070145a1f5
  | 6, 0, 14 => 0x10e80a2a379098000902800542850006c0a070f8a143602028a83f1c60002404050a87d436051507c1a2860d8082e2a0f835836025b0143e4d61606c8c050f87983646028b43e4260d8080a000f9f5836023e014001f64d008541f069098363830014546f60006c04050fa954641b028003e286
  | 6, 0, 15 => 0xd8085a1f06ab9a1e1b010143e1e60006d0405151bd400051507c502350d809d0050fb4d836380287c3caa600008549d0f835436050007c1a2860d918382a0f835836051507c9a2860da000a2a0f9ad83605151243e2861a06c0a1f0f0a183638010143e2460d8080a2a37b9983602028f8441f6
  | 6, 1, 0 => 0x6c0a1f208a14001b0007c1a2857106c0405151bd83646028a83e7d63286cc0051507d81202028883e0d60da60c0057f07d8001b01014fc6f50006c541f068a14371e01014541f62806c8c050f8798001b29014541f51a06c8c2a0f83580a2a1687c504260d8080a811507d83602028a83f1d6
  | 6, 1, 1 => 0xda6004051687d9140901014541f60006c1c05169bd40009010883e0d50d8080a2a0fa7983602638a83e0d60d8080a1f26b3583646010883e0d60da0004051507d800020287c3c4250d808aa051687d8042a0f834851f66a06c04050007d83602153803e0d60d8380a371507d83638010883e0d6
  | 6, 1, 2 => 0xd8080a2a0fc81804051687c84c160d980541f068a183602000883e0d60d98004050c07d8581b028b43e2860d8e0c0051507d8589a01014541f60d8380a2a0f8a1800051507d2242532824042a0f835836020031c3e0d60d9a404051507d83602110a83e0d60d8080a224607d8368001014001f6
  | 6, 1, 3 => 0x10e80a000f909836801507c1a286048080a12000a9812021507c1a2360d8e100051507d836051507c50c460002404050e0014363830014001f69086c04051507d8ca0202848541f6010e80a2a0f90983602028a83e6866a06c8c051507d8365701014441f60d8e004055807d83638010143ea76
  | 6, 1, 4 => 0x1014242a0f88da441b01014541f61a06c04050f93581238010a83e0d6000080a2a4e88d4581b01016121f60d8080a2a0fa9d80034048080a0052826804051507d83602028703e4d61486c04050f8798640901014ce1f6300080a1f0f1098364640014541f6001180a1f0f10943602028003ee66
  | 6, 1, 5 => 0xd8e004000387d9281b010a83e0d60002404050005d4360202af43e1e6160080a2a0fc7d8042a0f83484c463606c042a0f8358ca02028a8ce1f60d808242a0f835800090d8080a2450d8e004071507d80009010142e2a50d918442a0f8358001b41014001f5160080a1c0f8798360202888de0d6
  | 6, 1, 6 => 0x1205000a1036021519c3e0d64d06c04051107d804e80287c3c4260d8a83e0d1448d804051519c3e2360d8e00a2a0fc8d8002c010703e1e50006c04223783548c3a028a83e4260d8080a2a0fb2d85802028a8de4261600854b50f8359c41b01014001f60006c04053107d436e81507c1a286
  | 6, 1, 7 => 0xd808541f069b5800051687c504250d80844e30f8358001b01015021f516008741c1507d8121b1e014541f60d80998051687d9c41b23014541f604814541f0f0a183602028a9d21f60006c0a1f268a14001b029243e2856a06c04053f07d83602238a83e0d60006c8c053f07d41202028a83eec6
  | 6, 1, 8 => 0x328240405000a9836021507c1ac960da09d0051507d83724028a83e2860486c0405038a983602028883e4d60d9540a2a0f8a1812021d0145a1f60d814542d0fa458360202a98441f60d8080a220f83583638010a8de0d60d808541f069ad800090101400c750d80964050f8798360216a303e0d6
  | 6, 1, 9 => 0x9286c04051507d83646010e85a1f60486c0a2d0f8a18581b01015661f60006c04220f8354129a01014541f6000d004055a9bd43638010e85a1f60486c04050001d83655028003e2860da600a2a0f8a18360274014fc1f60d80844b50f835836a9010143e1e60006c04050fa7940422330a83e0d6
  | 6, 1, 10 => 0xd8080a3e0007d83646028883e0d60d8143e1e143258121b01000540d60d8e14c2a0f9ad83660010143e2463286c042a0f8358120202800542360d8080a3e1507d83602028dc3e1e600024043a1687d45802028003e4260486c0405152318360202a4c3e4d64506c04051507d8ca02028a83e236
  | 6, 1, 11 => 0x1906c04053387d87002028a83e2360006c04050fa9d400505b0143e1e50d808541f0688d83602380a83e0d6048080a1c0f879804056b0a83e2360002404050900143605151bc3c2862806cc0050f8798360e740145a1f6048e00405000a983638010140e1f62806c04055987d8123801014921f6
  | 6, 1, 12 => 0x480854b50f83583602151ec3e0d64d06c042d0f8359141b23014541f60006c70020387d43638010a83e0d60d98004220f8358001b230883e0d50d809d0050a87d83605938a83e2860d8080a2a0fc9981202028a83e4d60006c0405151b945846028a83e4261a02404050f87981202028a83e8f6
  | 6, 1, 13 => 0x282d874051507d836021d0dc541f60d8080a220f9098001b01014001750d91804050f90583680010883e0d61606c04052a07d8364507014541f60d808741f0f035a1e02028a83e4260002404050019d436021d0145a6f60d8e004050f90583638010003e0d63286c8c2a0f835836e474015661f6
  | 6, 1, 14 => 0xd8080a2a0fbb1800090287c3c285000080ab30f90943602530b43e0d60d809d0050fa7993402028a83e5860d95c04051507d8001b010e85a6f501014541f11b61a241b01014541f60d8e00a1f0f0a19a81b30014541f64d06c0405151bd8360223814002a60d814542d0a07d80009010143e415
  | 6, 1, 15 => 0xd8a9181f068a18121b010485a1f601014541f119598009a010a83e5850d808302a0f8358360202870de1e60101444660f83581260010a83e0d61602404051687d8120e01014541f60006c8c050b8a94363801014926f60006ca4050b8a943602029243e6b60d809d0220f83583638230a83e0d6
  | 6, 2, 0 => 0x1014542d379098a009010145a1f60d80854b537835800090d8080a075048e80a2a0f8a181202028a83e84604a00042a0f8358001b028b43e915000d08c055a87d43602028a8de4d6048080a2a0fb11864090d8080a0060d808541f06c618681b01014de1e6160080a7e0f909836050007c3c286
  | 6, 2, 1 => 0xdc5804051687d83602740142e2a61902404055a87d83605530a83e6b64d06c04051507d8001b01014de415878b0041c1507d83646028a83eec61486c04055987d8121b01014000d6148080a2a0f9098121b470080a0060d808441f06ab980002111983e0d5010a83e1e0690980065048080a005
  | 6, 2, 2 => 0xd8e004050f9358363801014921f61a009d0055a87d83602718a83e0d60006c0a6f0f0a1400091c0080a0050d808742d0f9f58372901014541f69406c04051507d800090d808000d50d8080a001508d9341b01014001f60d838042d0f8358000901014002350d8080a1f0f3058001b010147c1f5
  | 6, 2, 3 => 0xd808547e0f8358ca1b47014541f60002404050f9354000901014921f50d8080a2a0f83587002028b43e4260d980042a37835836461d0145a1f60d91804050f9358581b0107c3c0d60da000a2a0fab9836021687c1a4261606c0405169bd81202028483e1e60d8380405151bd8001b530a83e6b5
  | 6, 2, 4 => 0x6c8c3a1687d436050e0a83e9160006d002a0fab94a01b0107c3c0d60d8083e1e550358a01b010145a6f60d8e80a2a378a183680010a8de0d64d06c8c051507d80405152d43e2360d8080a2a37b119341b1507c1a2860d8080a2a0fa3d88c02028b43e426013a00ab30f90983602154a83e0d6
  | 6, 2, 5 => 0xd8080a180f8358363847014541f60d8e08c052487d8522c01070541f6329180a2a5a87d8000901014302a50006c04470280140405000b43e4260006c0a2d0a07d436021507c1a7d60d80800b50f8358681b028a83e9160d808541f06a6d836028d8a83e0d60006c042a0f83543602028003e4d6
  | 6, 2, 6 => 0x10143e1e069098c002028a83e23601014302d0f90985809028a83e2861482404051687d8001b0287c3c2850d9180a2a0f9358681b230143e1e60d8e11c050007d8126001014002a60d98004050387d8129801014541f60d8087c220f8358000202a743e1e58906c1c051687d83646028703e1e6
  | 6, 2, 7 => 0xd83804050007d8000202ad43e6d50006c0405379354001b01014926f56a06c042a0f835804050f8789a4260d8e174051507d83660010a83e0d6010146e2a0f909836020287c3d2b60d80874e81687d8581b010145a1f60d808541f120358001b010603e0d523014542d0f90983646152d43e0d6
  | 6, 2, 8 => 0x3282404050f87983602028003ec4601014541f214b583602028883e1e60d8e80a2a0f8a183602028a83e8460d8080a2d0f80d83680010a83e0d6000083e1e0690940002028b4de4250d8080a2a0fb1183660010003e0d60006c8c050f9056581b01014541f60d808001f120358043a028a93a1f6
  | 6, 2, 9 => 0x6c04050008d4581b230145a1f60d8388c051507d8360202a4c3e1e60d8e0c02a0f8358589a010a83e0d60db6404051507d83682028a83e0d60d83804050c07d8363807014541f6048080a2a0f859836600287c3c2860d8e80a000f8a183602112303e0d60da0004000f835836f730014541f6
  | 6, 2, 10 => 0xd809d0050f90580405330a83e0d6048e004050f87983646028a83ec460d8e1002a0f8358121b0107c3c0d60d8080a2a7a87d8681b028b43e2860da600405151bd836021507dcc0d6010e8541f069098000907014541f50d8080a7e0f83583657010883e0d6048080a1f0f08d83660230a83e0d6
  | 6, 2, 11 => 0x480826051507d8001b011f83e0d52406c04051507d83602028483e1e62806c8c051687d80405151bc84c160486c045502801800090101400b551606c0a2a378a18a09a010a83e0d60d8080a180f90983646400a83e0d60006d042a0f835436021507c1b2368786c04051687d8121b01068541f6
  | 6, 2, 12 => 0x1602404121507d836050f878512361906c04050f891812027e814541f6048f004051507d83605152cc3e2860d8147e2a0f8a180002028b43e42500008cc2a0f8354901b01014001f60dba00a1f0f0a19c41b010a83e0d65586c04050f9358001b010143e4d50d8380aa61687d8360e028b43e0d6
  | 6, 2, 13 => 0x6c1c05151bd43602028a9192b6002ac04051507d40009300080a00500024040500091436020287c480d64d06c04220f8358368e010143e2460d8088e050f8798368e230156a1f61a0080a2a37909800090101454245000001202028610001b070b43e0d502800541f14109800001a0080a174
  | 6, 2, 14 => 0xd8083e1e069618001b0107c480d51486c04051687d8369801014001f6300080a2d0f90980046028b43e4250d8e00405378798a01b028dc541f60d8080a1f0f1ad83602029f83ec46148240a2a0f8a183660010143e4d66a06c04052487d8001b230143e4d50da6004051507d8001b23014921f5
  | 6, 2, 15 => 0xd809fa05151bd812020287c3cda616008541f0690983602028a83f2e60d8e0c0052487d804050e0a83ec460006c04055187d436021107c9a0d600014546f141094360202a20001f601014001f213058581b028003e2860d8094c220f835836020287c3cc96160080a1c1687d8360202a20541f6
  | 6, 3, 0 => 0xd8080ab00f835836021f0a83e0d60d8080a3e4607d83602028a83e1660486c0405000798121b010a9180d60d8e004056107d836020287dcc4d69286c042a0f83583602740143e4d60d8080b271507d8360274014921f63286c04050f8798369823014541f604a68042a0f8358002c010705a1f5
  | 6, 3, 1 => 0x190d004055a87d81205150b43e2860d8080a1f0f08d836021f0003e0d60d80874051107d83602028003e1660d8e004051707d86802028003e4260d8080a810fb118364602a20541f63606c0a2d0f8a186409010a83e0d623014541f213058372f010a83e0d600008382a0fb11404e8028b43e426
  | 6, 3, 2 => 0xd9800a377f07d804051507c853060d80826051507d8680202ad43e0d63286c8c050f8798001b028b43e0350d8080e2a0f835836020f8781a2860006c1c050007d43638010143e1e60006c04b00f8354f21b01014441f60d8080a1f12109836f7010a83e0d60d8080a1715035a1e1b028a83e286
  | 6, 3, 3 => 0x120202891004051507e5642601014541f214c58360202889fc1f600014001f14109436020287c3ca560006c1c050c07d436021107c1a4261482404121507d804050007c853060006c0ab30f8a14120218814541f60006c041715035436020001c3e0d60d8e004051987d86846028a83e426
  | 6, 3, 4 => 0xd808001f06a25836025b07c3c0d61606c0a7e0f8a1934021507c1a5860dcc804051507d83657010a83e0d60d8e08c050f879836027e814001f60d8080a371687d836021507c1a8960dbdc8c2a0f8358581b01048541f60d8080ab30fcad836020287c9aa864d06c042a3783580034012d43e0d5
  | 6, 3, 5 => 0x508080a2a0f835800091e014541f50d839d0051507d836467e814541f61a02404051687d812021d814541f6000c804056387d400505b0145a1f5048080a1c1687d8521b028a83e2860d8a83e1e068a18001b010143e2150d814542d378a18a01b300145a1f60498004050f87980405110a83e426
  | 6, 3, 6 => 0x1014242a0f9098640901014002a61906c04050387d8581b01014441f60dccc04051507d836021d2985a1f60d814541f3b0a18360218814546f60d808742d0f8358581b01014561f604808242a1687d8373223014541f60d8080a3e0f835812021507c1a4260d808aa050f891812021507c1a846
  | 6, 3, 7 => 0xd8080a070f8359341b010003e0d604a380405000a98368e010140e1f60dba00ab30f8a1836f701014921f6190080a2a0f88d9d0051507c504260d8e00a2d0f8a18001b010f83e0d5048080a3f1507d80009010140e2a54d06c042a0f835800a1010a83e0d50d8080a1f0f369812020287c3ce66
  | 6, 3, 8 => 0xd8e004058487d836801507c1aae61906c04000f835804051507c1a2360d8080b341507d8000901014548c50d8e004490f8358366001014de1e60d91804051523180009028b43e285010a83e0d3b1098a01b01014441f61906c042a0f835836601507c1aae60002404050001d4120202800540d6
  | 6, 3, 9 => 0x4d06c8c2a0f83583602028a83f3660d808541f268358368e010003e0d60d80854490f8358681b0107c3c0d61a06c0405169bd8000901000540d50006c04070f83543605000b43e2860486c043a0280183602028a83f3560d808381f0f0358368e010a83e0d60d8080a1c169bd8001b010145c1f5
  | 6, 3, 10 => 0xd81454b50fa458581b010143ece60dbdd1c051507d87002028a8de426000c804053387d404051507cd64260d8080a1f0f1f58042a1687c1a4260d808546f069098373723014541f600008541f0688d5561b010143e1e60d8080aa60f9058681b01068541f60d808541f06c7d836020287c820d6
  | 6, 3, 11 => 0xd8e14c2a0f835836050f8789a2860d8080a3f151bd83602028b43ec160d8146e2a0f8a18360218814001f601014541f6490983602029bc3ce660006c041f20835452029c014541f60d8143e1e068a18001b01014661f50d809742a0f835836050c0b43e2860006c8c056107d4521b01048541f6
  | 6, 3, 12 => 0x1a0240a2a0f8a18120202800544260d8080a070f9098581b010b43e0d63602404051687d8360e010a83e0d6048080a121687d89e0901014541f66a06c04050f8798f21b01014541f60d9180a2a0fcd98001b0f8781a2850006c0a2d378a143638530a8921f6000080a220f9094368e230a83e0d6
  | 6, 3, 13 => 0xd808441f0f0358363a1507c1a2860d808541f06a1180009010485a1f50d80874050c07d8121b01014441f60d8080a1f0f279836021507c1ac460d809e82a0f835a1e0901014541f601016282a0f9098360274015841f60d80876051507d83680010143e1e604b4004051507d8364618814541f6
  | 6, 3, 14 => 0x251c0202801436d9010a83e0d6010e80a1f0f10987002028003e426329180a2a0f90983660230143e1e60000012020281d0120288814541f60493804051507d836020007c1a4260d8e0c0050f8798363801015661f6000c812020280143602028a8f60d60d808242a1687d8a01b010b43e0d6
  | 6, 3, 15 => 0xd8080aa60f9358360220014541f60d8080a3f0007d836020287c3ca761a06c8c051687d83602028883e7660d8080a1f2683583602029243e0d60d8080a1f0f48d8001b010a8f60d50d91404051687d8901b010140e1f61602436020280180002028b53a1f50002404050003543646028705a1f6
  | 6, 4, 0 => 0xd8080a1f0f2b98681b028a8de2860da60043a1687d87046028a83e4260d8080a2d0fcada241b07014541f6000001202000351c41b010143e1e63606c0405169bd8000202800542350d80880050007d836461507c1a4261602404053f07d804051687c1a4260d808aa3a1687d8001b028b43e285
  | 6, 4, 1 => 0xd87404050007d83602028885a1f60d9180a3f1507d812022a814002a60d808aa050387d800021687c1a42501014302a0f909836460287c3ce668786c0405151bd83602028a83f3960d87404051507d8001b010156024504808541f0f0358001b010883e7650006c041f268354001b011243e0d5
  | 6, 4, 2 => 0x48080a2d0f88d8001b010885a1f50006c04550387d43602028a83e0360d808aa2a0f8358001b23014548c50d8080a1f0f2a18581b010143ea560d9800a2d0f8a195602028a83e4d60d8080a220f96183602028003ea062806c0a2a0fb258ca09010145a1f60d9148c051687d8363802a98921f6
  | 6, 4, 3 => 0x2786c04051507d8042a0f83484c161606c04053f1bd8000901014004251600838001507d8581b1507c1a2861606c04050c07d81205090a83e2866a06c04058487d81238010145a1f6070080a2d0f9098121b010b43e0d60d8080af40f835836022a8003e0d60da60042a0f8358001b1c298921f5
  | 6, 4, 4 => 0x1a06c0a000f8a1836021d0143e2462806c04050c07d8373a01014541f68786c04051507d8c002028a8de426160080a1f0f109836e8028b43e2860d808546f0f03589e1b01014001f60006c04f40f835436d001014541f60db91d0051507d836020287c9a4260006c0afe0fb2543602028485a1f6
  | 6, 4, 5 => 0xd8080a2a0fced86409010143e1e60d80874cc1687d8360e02a98541f60d8380a2a0f83583602028883e2868786c04050007d80405152d43ec46160080a1c151bd812051519c3e2860d8145a1f1448d8001b010485a1f50da6070a61507d836f701015841f60d8e01c052487d8360274014548c6
  | 6, 4, 6 => 0x6c1c2a0f835412020287c3c0d60d80874220f835836f7010143e1e6000b0041c151bd4366002bf83ec9601014541f3e9098d81b230145a1f60d8080a000f89989e1b23014541f614824360202801836021f2303e0d60d8088e051687d8364e01014541f61a008541f0690983602028a83e266
  | 6, 4, 7 => 0x1606c04053f07d836021687c1a5860d814541f958a18000001014002340dbdc8c056107d80032010156a1f50d8e0041f0f035836029e0a83e0d60d8e00405169bd8f21b010883e0d6048080a1f0f135a1e1b23014541f6028a83e0d1410983602028b43e6b6048080a371507d8120202868541f6
  | 6, 4, 8 => 0x80a180f9094360202a303e1e60d8080a2a4c87d83602660a83e0d63d02404051687d83638010143ea2600024041a1507d4581b6f814541f60d8096c051107d83602028b43ec9600024041f0f035404051507c3c23628024c0051507d83638010dc541f60d918041f0f03585802028a83ec16
  | 6, 4, 9 => 0x3286c04051687d836020d000541f6002ac04050f9354c002028003e4260d809fa2a0f8358581b070145a1f60d80844fe0f835804050007c484260dbdc8c050f879836020007c3c0d69e86c04051507d83602028a8de5860d814442a0f8a180009011540a00501014541f121098002a0f83450425
  | 6, 4, 10 => 0xd8380a2d0f80d812051507c502361606c8c053f07d8680901014ce1f60d80a7c051507d83732010a83e0d60d8080a2a4e07d8580202870001f61482404050a87d8121b01014002d604808742a0f8358001b01014a81f50101454fb0f9098001b228145a1f50da6004052487d90002028a83e426
  | 6, 4, 11 => 0xb0041c0007d4581b010143e246160080a171507da1e1b01014fc1f60d8080a37151bd836020287c48a060d918541f0f03587060028a83e4261606c04054087d83638530a83e1e60d8080a6f0f0358121b1507c1a2860d8080a2d0f88d8a01b070145a1f601088541f069098581b010142a1f6
  | 6, 4, 12 => 0xdcc88c2a0f8358360202888cc1f60006c046f0f0354001b0e814001f53286c8c051687d8a01b30014546f6161180a1c1507d812020287c3c4263606c0a2a0f8a183605090a83e2860486c04050c0b5836021687c1a2860006c3a051507d43638010145a1f60d8080a6f0f1358c046028a83e426
  | 6, 4, 13 => 0x1906c04050f8798681b01014441f60d8080a000f96181202028a9180d60006c04050f899436051519c3e2860d8080a1c1107d8001b028a83e0350d8080a2a0fcfd8002c23070541f51606c04220f8358360202a403f2b64d06c04050f8798362a0f834ec286000080a7e0f9094a01b010143e246
  | 6, 4, 14 => 0xd8080a1f0f0358362a1687c1a28600024042a460354368e010143e1e6160080a006387d81260010145a1f6048080a2a4e88d836051507c506d60d918042a460358a01b010883e0d6a006c04051507d836025b0b43e0d60daa404051507d8000e028b43e4250d8e08c051687d836021d0a8de0d6
  | 6, 4, 15 => 0xd8080a6f0f109836051507c50c960d8080a1a0007d800020287c3c2350101454e90f9098521b01014fc1f60d8080a371507d8360202868541f61606c04055807d83602028a83f4160d80a682a0f8358000901014001e50d814541f141ad81202028a83ec161606dbe053f07d8121b01014fc1f6
  | 6, 5, 0 => 0xd8080a2a0fcb5836020f8781a7d63d06c04051687d8001b028883e2850006c041a1507d4121b070145a1f60d8080a2a0f9718a01b01015601f616024042a0f835800020287c484250006c041f0f035436051507c1a9160d8080a370007d836020287c4826616009d01c1507d8580202870fc1f6
  | 6, 5, 1 => 0xdd0804051507d8363802a983e1e6160080a121507d8002c01070fc1f50006c041a0007d436025b814541f60d8080a000f9718520202870541f62806d00051507d8123801048541f60d808622a0f835804051107c1a426048087405000a9836021d0140e1f62806cc0050007d836025d0143e1e6
  | 6, 5, 2 => 0x8441f069094001b010e80e1f51486c04050a87d836021d0a83e0d60d9180a1f0f13583646028dc541f628024042a0f8358121b02800542860486c04050a87d8043a028a83e2360d809e4050f87983638028dc541f60d9180a1f0f03583602a1814541f60006c541f06a454368e230143e1e6
  | 6, 5, 3 => 0xd808382d0f8358043b028a83e236160088e051507d83716010a83e0d6160080a2a3387d83602028a8dec160006c70371507d436600107c3c0d60006c8c1f0f03543660010145a6f63c86c042a0f835836021d0003e0d60006c70a60f8794002c01048541f5280080a121507d836051507c50236
  | 6, 5, 4 => 0x878d004055a87d836461d0a83e0d6010140e2a0f90983602028b43e7d61606c042a37835836381d298541f60486c04220f8358a002028a8ce1f6000080ab00f909436f701015661f60d8080a2a0fbe59ee02028a83e4260d8e80a1f0f0a18681b010b43e0d60da00041f0f035836020287c3cc46
  | 6, 5, 5 => 0xd8087e2a0f8358001b010b43e7d51606c043a1687d80405152303e4262806c042a378358001b2f814001f5048080a221507d836020f879cc0d60d809d01f0f03583638300dc541f60d8145a1f068a1804050001c3e4260d81454140f835836051507d2242623008541f06909870021507c1a426
  | 6, 5, 6 => 0xd8380a371687d8580901014002a61606c04050387d8001b010143e1152806c043a1687d9a81b010145a1f60006c5a1f068a1468090d8080a0060d87404050387d836460287c3c4267b9180a2a0f909836050c0a83e28601000541f069098001b150503e0d50d808441f069d983602152cc3e0d6
  | 6, 5, 7 => 0x2806c04050387d8581b010a83e0d600024043a028014d80901014541f60d808442d0f8358001b02aec5a1f50d9180a2a4603580405151bc1a426160080a2a0f88d8121b010140017614824042a0f835800b9010143e1e50d8080a000fb0583680010145a1f6028a83e1e14109836020f8781aae6
  | 6, 5, 8 => 0xd9808c051687da1e1b010e85a1f6002ac04050f8794581b010143e4161606c04000f8358363801048541f60d80a702a0f83583638300145a1f60d808441f06961836022a8143e1e60d8380a2d0f8a1836021d0143e4d64a02404051507d8520202848541f601014546f2147d8a00901014002a6
  | 6, 5, 9 => 0xd80a8a051507d8002901048541f50d8080a2d0fc8d83744010a83e0d64d0080a2a0fb11836021507d540d60d8080a22151bd8360202a40541f604808541f069d983646028a83ec160da6004050f8798001b230a9180d5010e80a2d0f90980002151bc1a425280080a2a0f88d800090d81400285
  | 6, 5, 10 => 0x3606c042d0f8359c41b010145a1f6680080a2a0f88d86402028a83e4261606c8c2a0f8358360202870301f600008742d0f90943605151f83e286048080a591507d85202028a8ce1f6010143e1e2130583602028a83f4662806c04050f9058a01b010003e0d61606c0a1f0f0a193402028a83e426
  | 6, 5, 11 => 0x4808541f06961804051507c1a4260d809d02a46035a1e1b010a83e0d6470080a2a0f90986402028003e426048080a2a0f9ad8120235014541f604808542d0f83587002029243e4261a06c541f068a1a1e0238014541f60d8080a2d0fab98681b01014301f60d91404051507d81202028a83e6d6
  | 6, 5, 12 => 0x1014001f06909836021107c1a2860da6198051507d83608028a83e0d601014541f2690991c02028003e4260d8e004051107d81202028a83ec960d8080a2a0fcc58d81b01014546f60d8080a2a578358360202acc3e0d62806c8c2a0f835800020281c3e42500000120515051036051507cfa286
  | 6, 5, 13 => 0xd9148c051507d8121b01014240060d814541f144758360202888541f60006c042a578354001b012cc3e0d50d91404050c07d83602151bc1a7660d808541fa3835800021507c1a42501014001f2147d8640901068541f60002404051107d45802028a96a6f60d91804051107d8121b010e85a1f6
  | 6, 5, 14 => 0x143e1e141094581b01014921f60d80998050f8798581b011f83e0d6000b0120202801436050007c482860d8080a2a4987d8520901014002a623014541f0690991c46028a83e4260d8080a001107d836051507c482860006c0a180f8a1400020287c8242500008001f069094001b040a83e0d5
  | 6, 5, 15 => 0x30008541f06909800461507c1a425160080a2d0f90981c02028a83e4260d8080a2a379ad836024607c3c0d60d808542d378358121b01014006760d8092e2a0f83585202028a83e2360d8096c220f8358120202b58541f61606c04050f93583602028a8de6d623014541f2147d83680028a83e286
  | 6, 6, 0 => 0x4a06c04051507d900021507c1a42601014541f2131183602028a8dec962806c04050f935858020e0a83e0d60480874050f879836020287d544d60d814541f0f2458121b010143e4160d9180a221507d83602151bc1a58600140120202801436221507c1a2860d8096e050b8a98521b010a83e0d6
  | 6, 6, 1 => 0xd8e0042d0f8358001b029f83e2850d808001f069d981202028b43e0d60dbdc04051687d85802028016a1f6049d404051507d8001b0e8140e1f50486c0a1f0f0a18001b01014446f50d80855480f8358001b01015201f53606c04050007d9ae0901014541f61d014541f1410986409010145a1f6
  | 6, 6, 2 => 0xd80844660f8358ca090d8080a0060d9141c051687d80009010b43e0d501014542d0f88d8a01b47014541f60d8080a227187d8681b010143e2460d808e005151bd8d81b23014541f60d918042d0f83583602742cc3e0d63606c04050c07d8360202964541f60d8080a1c0f891804e81507c1a426
  | 6, 6, 3 => 0x20287c9a425000080a490f909436461507c1a7664d06c041f0f03583602028003e6d62806d1c050007d83602028a83e7860d8080a2a0f9ad8360235014541f60d8080a2d4607d81202028a83e566161180a2a5a87d8371601015f41f6
  | 7, 0, 0 => 0xd8096c051507c1ae500d8080a2a0f879c001b010e80a1f0f3000363801014001f6001943646028a83ec00048080a2a5a87d8001b010a83e0d143000363801014541f61606c04051507c3ce1b300080a2a0fb25c001b01014541f11b06c04051507c1a2870002436020280054c003286c04051507d800000d8080a220fa8003602028a83ec96
  | 7, 0, 1 => 0x121b0101400a321a06c04051507dc001b070080a2d0fb06c700274014541f7000080a2a0f87884c000d8080a2a5a9bd8366001014002a0fb800001b010b43e0d50006c04050c0a83ec000498004051507d8001b012d8541f06b350363801014541f70d8e0c002028a83ee000d8e08c051507d8001b010154c2d0fb0003602028b43e0d6
  | 7, 0, 2 => 0x6c8c05152d43ec500d80874051507dc001b028a83e0d1430003602028a83e7d60006c0405002d43ec2c0d80874051507dc00500d8080a1f0f300036020287c3caa6000d036021507c1ac000d808382a0f8358001b300080a2a37b000581b010143e1e60006c04051687c84c340d8080a2a0f835c121b01014541f0f386c04050e0a83e0d7
  | 7, 0, 3 => 0x6cc046028a83ec1b7b8e004051507dc36027401454b50fb800363830014541f60006c04221507c1ad0f0d80874051507dc001b400080a2a0fb00000020287c3c4250006cc002028003ec000d8080a000f8918360202888541f06b801a81b01014541f60006cc002028a83ec000d8080a2a0f891800000d8a83e0d142800001b01014301f5
  | 7, 0, 4 => 0x36021107c1aa00160080a2a0f9098001b01014441f06b43c581b01014541f70000036020287c48ae20d98004051507dc00000d8380a2d0fa86cc00274014541f70486c043a028a83ee007106c04051507d800000d8080a7e0fa86c04051507c3c287000003682028a83ea000d8080a2a0fc8d800090d8080a1f0f3000043a028a83e426
  | 7, 0, 5 => 0x6c8c021507c1ac1b470080a001507dc001b1c008541f06b0a4581b01014541f70006c0405038a83ec000d8080a1f0f0a1800000d8080ab00fa8b0121b01014541f71906c0405000a83ee00048080a2a0f8358001b7b8080a2a0fb06c7002028a8921f70d91804051507c1ae1b1c0080a2a0f835c0032048080a2a0fb000372f01014541f6
  | 7, 0, 6 => 0xdbdc04e8028a83ee00048080a2a0f909836025b0e80a2a0fb8b03602028a85a1f70006c0405151bc1ac000d814541f0f0a18001b012d80a1f0f300036f723014541f60006c04001507c1ac00000d004055a87d436021d014541f1438003602028a9181f60000012021507c1aa000006c04050b8a94001b0101400070fb06c0405000a83e0d7
  | 7, 0, 7 => 0x12020280054a000006c04050387d4001b01014541f06b0003602028703e1e60006d1c02028a83ec1b0101454b50f835c00320d8080a000fb0a4121b01014541f70006c7002029243ec001906c04051507d800000d808742d0fa801341b01014541f60d8080a001507c84e500d8080a2a1687dc001b010e80a2d0fb000001b010a8de0d5
  | 7, 0, 8 => 0x6c7005530a83ec340d80874051507dc00000d8080a1f20a800001b010003e0d50da607002028a83ee000d80974051507d836021d014382a0fb800001b010a83e0d5000080a2a1687c84c000d8080a2a379098001b010a96a1f06b0000002028a83e2350006c04050007c1ac000d8080a2a0f9358001b470080a000fb000681b010143e1e6
  | 7, 0, 9 => 0x6c74051507c50c000da00042a0f8358001b01014541f6230003660010a83e0d60000036461507c1aa001606c04051687d8001b070080a2a0fb000001b1c298541f50da0004051507c1ae090d8080a2a1687dc00000d8143e1e14286c045502800541f70d98004051507c1ae000d9180a2a0f8358368e300080a2a0fb800368e23014541f6
  | 7, 0, 10 => 0x6c0455028a83ec00000080a2d0f909458340d8080a2a0fb80036021507c1aae60002404051507c3cc000006c04050f935400000d8080a490fa86c8c02028a83e1e700000000901014008000d9180a2a0f9098363801014541f0f386c04051507c1aae70006c04e81507c1ac000d8080a000f9098360274014541f06b800a01b010145a1f6
  | 7, 0, 11 => 0xd8080a2a4607c1ae1b01155d0051507dc001b1c0080a1f0f300036029e014541f600000360e028a83ea001a0080a2a0f90983698300080a2a0fb8003602028a8de1e6878d03602028a83ee1b01014542d0f8a1c0002028a83e4260b000581b028a83e286000243602028b43ec000d808aa050007d8001b4c0080a2a0fb06c04e8028a83e427
  | 7, 0, 12 => 0x3602029bc3ca000d8080a2d0f8a18001b23014541f0f306c043a02800541f70002436051507c50c000480874051507d83646010e80a2a0fb80036027e814541f60d8e0043a028a83ee000d8080a000f8798001b010a9181f06b00000051507c504250d8087470028a83ee000002404050f879468090d8080a2a0fb8003646010143e1e6
  | 7, 0, 13 => 0x36051507d22a090d8080a2a3387dc001b010c40a2a0fb000580901014541f60000036020287c3ca2c0d91804051507dc581b1c0080a2a0fb8003602530a83e0d60486c0405090a83ee000d814542d0f8a18001b012d80a2d0fb06c0405530a83e0d70006c043a028a8dec1b013a00a2a0f879c009a0d808541f06b2683602028a83e0d7
  | 7, 0, 14 => 0xd980043a028a83ee000d91874051507d8001b010a83e0d213000581b01014546f6000d03602028b43ec000d8080a1c1687d83602028a83e0d213800371601014541f60006cc0020287c3cc000006c8c050f8794a01b01014002a0fb80036021d014001f60d80874051507cfae000d80874051507d80050048080a2a0fb0b0360202800541f7
  | 7, 0, 15 => 0xb03602028a83ec001482404051507d8581b01014547e0fb86c043a74014541f70486c7002028a83ee000006c0a2d0f8a14000202800541f213000001b028a8281f50486c04051507c46e000d8080a3f1507d800500d8080a2a37b00036020287c3ce660006c04e80287c3cc00230080a2a0f9098ca090d8080a2a0fb8007002028a83e426
  | 7, 1, 0 => 0x360202acc3ea00000080a2a0f909400500d9180a2a0fb0021e1b01014541f6000240405150b43ec001a06c0a2a0f8a18364601014542d0fb800d81b010145a1f60d809d005152cc3eed41606c04051507dc581b300080a2a0fb800581b23014541f60d8e00405150b43ee002806c04050007d8000001014546f212800581b01014001f6
  | 7, 1, 1 => 0x6c7002028b43ec090d98004051507dc000016008382a0fa800580202870541f6000a43602028a83ec00300080a2a0f9098000023014541f21280036021507c3c0d60006c0405150b4dec001606c04053f07d8a01b013a00a2a0fb86c0405530a83e1e70d8080a2a0f8781ae1b013a270051507dc000001014001f2128b0360274014541f7
  | 7, 1, 2 => 0x1a06c7002028a83ee000006c041f0f035400000d8080a2d37a800a01b30014541f60006c04050f8789ac000d8080a371507d8001b23014542d0fb000360202a983e1e60006c04050f8781ac000d8080a181687d8521b013a00a2a0fb8003602028005a1f6000001202028b43ea000d91804051687d8001b013a00ab30fb00004e8028a83e426
  | 7, 1, 3 => 0x6c04050f87884c00000240a2a0f8a143602028a9fc1f06b8003638028a83e28600000366002bf83ea340d8080a001507dc001b010e8541f06b06cc002028dc541f70d809d005150b43ee1b0101438001507dc0034048080a2a0fb06c043a02a98541f70d80874051507c1ae340d91804051507dc0000282d80a2a0fa800120202870541f6
  | 7, 1, 4 => 0xd03602028a83ec001606c042a0f8358a01b01014541f06b800120202848541f6000003605151bc50a2c0d8080a2a0f835c001b01014541f60b00036051507c511860006cc002028b43ec000006c8c051687d436021d014541f213800681b01014546f60006c0a001507c50c000d80854fe0f8358001b01014382a37b000001b010145a1f5
  | 7, 1, 5 => 0x80a2a0f83484c000006c0a2a0f8a14581b01014541f6238d0366001014541f7000d03646028a83ec1b4c00874051507dc000001014549d0fa800364602870541f60d8e004051507cd6e1b0115474051507dc001b010142e2a0fb0001202028a8ce1f60014036021507c1ac001a06c04050007d8001b013a00a2d0fb000360202870001f6
  | 7, 1, 6 => 0x710d03602028a83ee00048e004051507d800090d808541f06b0001202028a83e2360006cc0051507c50c090d8080a2a0f835c681b013a00a2a0fb800ca0901014541f60006c04050031c3ec1b013a00a1c1507dc001b01014442a0fb00000021507c1a425190243602028a83ee0001014541f2147d8001b01014541f95b000001b028003e285
  | 7, 1, 7 => 0x6c042a1687c1ac000d8080a2a0f9b583602028a83e0d2c3800360223814541f60d8080aa6150b43ee1b01014542d0f835c001b028a83e2891b06c04e8028a83f2b70006c042a0f834ecc00160080a2a5a87d8001b74014541f14306c043a66014541f70d8e00405000a83ee003606c04051507d8001b01014242a0fb06c04051507c1a767
  | 7, 1, 8 => 0xd808541f069618001b1c0080a2a37b0003602028a83e6b6
  | 8, 0, 0 => 0xd8080a2a0f87983602028a83e4260006c042a0f8354360202a98541f60d8080a2a0f8358360274014541f60d98004051507d8001b23014541f50006c04050007d4001b01014541f50d8080a2a5a87d8001b01014546f50d8080a001507d8000901014541f50d91804051507d8363801014541f6
  | 8, 0, 1 => 0x6c0a2a0f8a14681b01014541f60d8080a1c1507d8001b010145a1f50d8096c051507d83602028a83e2860d8080a2a1687d8121b01014541f6000080a2a0f9094a01b01014541f61606c04051507d83602028a9fc1f60d80874051507d8001b010143e1e5
  | 9, 0, 0 => 0x1b01014541f5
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31a203bfffbdc439e202bc619d03c019dfc3e442c4000423bb7bf9
  | 0, 1 => 0x71a26fc3fe623bc61df3bc619dfffe5df3bc619dffc619dfffe4c6
  | 0, 2 => 0x3b8619900084023335bb02bc7bbdf735bf0c400000d5484c63bc619d
  | 0, 3 => 0x2a86119ccca40ffc3fe62c400000ffc0084c431a203bf7bfd2ab7b39
  | 0, 4 => 0x330a48bc4084000031a60c4484060039e623bf7bffffce5dfc40615b
  | 0, 5 => 0xc439e203ab7b790031a20fff9ea43bb7bb93335bf0fffffbd03c1bbd
  | 0, 6 => 0xc439e200041a243bc0084fff5bf43837a60fff7bfdf735bf0fffe5df
  | 0, 7 => 0xc431a203bf7bff330c592ff3e5d2c439e62f73dff0c439e62fc3fe62
  | 0, 8 => 0xee86119febe55bfebff7bff8619908f3a2f003ff7bffce5dfffb7bf9
  | 0, 9 => 0xffffffffc06000c408400ffce59d2bc619dc7f859d3035a60fff1aa4
  | 0, 10 => 0xfffffff0039e20ffbfff93bb1aa03bb7bfbffbe5dbfffe4c6fffe4c6
  | 0, 11 => 0xffbe4c201400843ab7b79004000603c019d03c0084c4384003bc0084
  | 0, 12 => 0x33041903bc0084fffe5dfff861993bc619d33f5bfd3bc61ddff3fff2
  | 0, 13 => 0xd579ee6c479e66000a40bfff1aa403c019df704190ff061903bfffff
  | 0, 14 => 0xc44840433041d0fc3e44230f404dc439e22ffbfffbc438442f700080
  | 0, 15 => 0x3bce5df3331aa008c200fff800803bc619dfff7bbdfff7bff1179ee6
  | 1, 0 => 0x3b884823837a602ab7b793bc619dc408402ff3e4c23337bfbfffe5df
  | 1, 1 => 0x42ffbfffb3bf5bf43bc61df33c0084fffffff3b861d9c439e20
  | 1, 2 => 0x3bf5bf400c1a2d3308482ffc61dfee8e5193bf7bfd0141aa43375bf6
  | 1, 3 => 0x37b7bcc8a4092abff7b2a8615b3bc41d4ffc61df2ac611fff3fff2
  | 1, 4 => 0xcc0a402c438400ccc8404ffc8484c408400cfca59fffc60c6c440004
  | 1, 5 => 0x3a8615b3806042c43ff7bcc8a40bffc8484cc0a402fc3e442c408400
  | 1, 6 => 0xffbffb9fc00000330008033c00842235b30ccf9e243335bf2eece51f
  | 1, 7 => 0xffca48dccca40deec611dffc008403f1bbdf73dff0ffca4863837a62
  | 1, 8 => 0x3b800800037b7bc439e62000615b33400843235b700039e200039e20
  | 1, 9 => 0xffc8484ccce55fc400000f43c4403bc61dffffe4c600c000d3bbfffb
  | 1, 10 => 0xffffffd333dff23b861d9ffffee6ddca4cfeec8404fffe5dffc3fe62
  | 1, 11 => 0xff3fee2ffb9ea01171ae62bc619d0040004ccc200dffc61df0031a60
  | 1, 12 => 0xffca486ccc0004ffc8484fe3ff723836042ffffff61171ae63bc0084
  | 1, 13 => 0xec0e402ccca4062a861190001a203bf7bfdc4c840d2abff39eebff39
  | 1, 14 => 0xfebff7bffce5df2ac611d3b37bf2cc08400cc3be2233f5bfd33f7bff
  | 1, 15 => 0x3bf7bff3034040f739ea0ee8e5192ab7b793031a203b061d2fc0e442
  | 2, 0 => 0x3335bf9ffc00842ab7b393035a60ee8e51bc40a40bfcce44f2a86119
  | 2, 1 => 0xfffdff403f1bbd3bf1aa4ffca48f3375bf4eece51d3335ae0ffc8484
  | 2, 2 => 0xc43df70fc39e20ffc41d4333dff0c439e20ffffee6f73dfb00031a60
  | 2, 3 => 0x35b70fc3fe620301bb00bc219f3bc61dfee3ff30fcfe44f0301bb0
  | 2, 4 => 0x3335bf00000119fffe5dfc739fb00001a20ffc008dffc00c6000200b
  | 2, 5 => 0xff35bf00000009003df70ffc208f11400c633041d0fd7e4c6fff9ea4
  | 2, 6 => 0xfebe55b014008408c615f3bf61dfff39ea0fffe5df003ff390037b79
  | 2, 7 => 0xc000dc4f9e2dffffff6f43de6003c61dffc3e55b0008400ee80000
  | 2, 8 => 0x33041d008c200feebff39ff3e5d2eeb7b39ff3dff00000000ffc019d
  | 2, 9 => 0x33341d0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfbbf9080000600fffff08ffff90804c06fff83e000ffff9fffbbf9f8
  | 0, 1 => 0xfbbf90ffb3f90000000f7ffff908f83e000fbbf908ffff908f83e000
  | 0, 2 => 0xfbbf9080000607b3359006fdffffffff9f8ffff90804406f7b335900
  | 0, 3 => 0x6a9e9084cca60ffbbf908ffe1000ffe1000ffff908fbbf9f8fbbf908
  | 0, 4 => 0xb32b60f0440600fbbf9f8044060700006f7b3359f704406f7ffe10f7
  | 0, 5 => 0xffff908fbbf908b335900fffff08fbbf908b3359f0fffff0807c1fff
  | 0, 6 => 0xfb3f90004406f7fba1000fff59f0fbbf908ffff9f8fff59f0fbbf908
  | 0, 7 => 0xfff5900fbbf9ffb335f07fb3f900fffffffffffff804406f7fffff08
  | 0, 8 => 0xffff908fabe908fbbf908ffff908b335907001efff4cca6ffffff9f8
  | 0, 9 => 0xffff9f8ffff9084cca608fffff086edeffff83e0f7b335900ffff908
  | 0, 10 => 0xfb3f9f70000600ffffff8fbbf908fbbf9fffbbf908fb3f000ffff000
  | 0, 11 => 0xfbbf00004406f7fabe9f8000000704406f7b7e1000ffff9080000000
  | 0, 12 => 0xb335900b321000ffff908fbbf908fbbf908b3359f700000f0fb3f9f0
  | 0, 13 => 0x95616f704406f7000a60ffff590000000f7ffff908fb3f90000006f7
  | 0, 14 => 0x44060000000f0ffff908b4f460ffffff0fffffff8f83e000ffe1000
  | 0, 15 => 0x6f7b3359000000007ffe10006a9e908ffff908fff59f700006f7
  | 1, 0 => 0xfba1607f83e0f0fbbf9f800000000440600fb3f000b3359f7f83e0f7
  | 1, 1 => 0xf7fbbf9f8fbb59f06a9e9ffb7e1000fffff0800000f0fbbf908
  | 1, 2 => 0xb3359f004c06ffb321607ffff9ff6edef08fbbf9ff05416f7b3359f7
  | 1, 3 => 0x149f74cca6086a9efff6a9e9ff00000f0ffe10f76a9e90fffffff8
  | 1, 4 => 0x4cca608f83e0004cca608ffeb0006edef084cca6ffffe10000440000
  | 1, 5 => 0x6a9e90800000004cdefff4cca608ffeb608480a000fcfe608480a000
  | 1, 6 => 0xfffff08f820000b321000b321000b335900fffff08b3359f76edef0f
  | 1, 7 => 0xffeb6084cca6086ede908fb21000b7f5ffffb3f9f0ffeb000b335900
  | 1, 8 => 0xfba1000b3359f795616f700000f7b321000b335900001ef086a9ef08
  | 1, 9 => 0xffe16004cca6ff4cc0000f83e00004c06fffabe00004c060ffbbffff
  | 1, 10 => 0xffffff8b335ff76a9e9f8fffff084cca6ff6edef08fabe908f83e6f7
  | 1, 11 => 0xfb3f900fffff0891210f76a9e9ff04406074cca008f8200f700000f0
  | 1, 12 => 0xffeb6084cc0000fffff08fb3f900b034000ffff9f0b3359f76a80000
  | 1, 13 => 0x6edef084cca6086a1e90000006f7b3359f04cca60f6a9ef08fffff08
  | 1, 14 => 0xfffff086edefff6edef0fb3359f04cca608fffff08b7f5fffb3359f7
  | 1, 15 => 0x91210f7b034000fffff084cca6086a9e9f8b33590000000f04cca608
  | 2, 0 => 0xb3359f7ffe1608b335900b0340f06edef084cca60f4cca60f6edef08
  | 2, 1 => 0xffffff8b3359f7b3359004cca60fb3359f76edef08b3359004cca608
  | 2, 2 => 0xffffff8fffff08ffe10f0b33fff8ffff900ffff900fffff08b3359f0
  | 2, 3 => 0x149f0ffff90007c1ff800000f7b3210f7fb3f900f83e00703019f0
  | 2, 4 => 0xb7f5ff800000f7ffff0f7ffffff807c1f08ffe160fffe10f70000007
  | 2, 5 => 0xfb359f0000060f001eff8ffe100700000f7b3210f0f83e0f7ffff900
  | 2, 6 => 0xffff90800000f700000f7b0340f7fb3f900fabe9ff001ef08001e9f8
  | 2, 7 => 0x7fffff0fffffff8fffff0800000f7f83e0f7000a608ffe1000
  | 2, 8 => 0x22149f004c060ffbbf908f83e0f0ffff908ffffff804c0608ffe10f7
  | 2, 9 => 0xb0340f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 329 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 329 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 329 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 329 then wireAt i else 0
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
  | 4 => 250
  | 5 => 2062
  | 6 => 3217
  | 7 => 577
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x53cdb7d853abd6fd535575c15336f6ab517a8b9c4c46646c4a8928b449d919ed471afb9845449c78444a648e442d7ad8421824f441dcf81041628a303f675db33ccc93143bcfe1773937667f37a1c1fc379a895536e300de36afcf6c3545a12331abb2b3319c0309315850ee30b830672b01b9922ab079cf29bfc9bc298dde5028a14e832896c33227fe802c240b760e23dd74822222699d214181c32114ac831eff3b281eb639f21e5d4e451e489d4d1d7c523a1b4ea85d1b20f9f61b12324119d43d1a146e2d811467a8731433cb1811d3f6990f2781f40e02ccff0d7484480c1909190ae629d50ad78fd1095a5f5906554ddb0541431503e51611005f696d
  | 4, 1 => 0x871f8206857b1f1c856bd33e850d45148453fca483b741bd8252cf8b81926ba3819016a78095ac6b807bd9d17f9d1cce7f38aed37f0986c67e3162867e302c6b7db38c827d4a42b17b31ac6c7ad417767a2e8d9f79f0e141792ac26078df6c3778c61ffb78b8d2c5782c91117674e183760a3f407406bd8073bd1824734cdbf97344669e728e21fc72623c2a71affecf70a3dfbc70869ef17075be3d6fdf9c656f5b169d6f048aa26e1b58186df17ecf6dbd709a6d4657776b09901a6a479f4969cbab3e6631bcce65a9e88a65876b37648af1ce633c0831626ba7686081090a5f159cd25e6746155d8b5c775cb5bdf559cf650558501d1d57007b4156fb4963
  | 4, 2 => 0xbf9281e9bf428ac1bd5f901cbc495d35bb627323bacee83aba822290ba70e6e0ba70384db9320b10b85f4b0bb85d4649b819b426b79011a7b6c56e7cb527d39bb4f06d85b42e3f92b40f5d0cb25405bdb063f71faf624dc0af2a48cdaea35b2eae8a2980ae5f6a31ae3bb153ac45f12baac3854ca9c24475a91199bfa6b3a069a51f0594a4e0479da4515ce3a3ace3e2a286453ba0b62ef5a090ec39a066734fa04e4c20a005a9e19fcb47789fc2f2ff9f8f9a359df10da39b11b16498e1c7d698cb857c979db84d97551e8d95a8dfcc939ba6ed9170174a9161d16490a3d7a08cd627388c70685f8bc6b09d8b9e46a58a56bc2f8a3ed8fe87bd00c68759423b
  | 4, 3 => 0xff7cceacfedf6901fc0f43e1fbd47d91fbae90b3fb7b197cfa5ca6eff97590c7f8620a21f7fdfd09f67baf77f55499dff4ec8ad8f4e45d71f407f2caf352ae49f2b9cd71f2a25a01f0d0c4f4ef98fa5ded54009eece207c6ec8ff6fbec0f0246eb80c4a4eb6ce44fe7b86343e77dd3bae5f9aed5e5bef759e54770e1e4452823e36704f6e2c5e8f4dffd8597de484e90ddaf0d25dc3abc6ddb6509b0da154bdad9f06228d750a2ead2056a4bd0757ce0cfc222b0ce5681e1ce0f7eb8ccf77074ca22c457c9fddd92c5eaa1bcc3e1f3dfc312f67bc2f8bb1cc1fe0209c1c8de44c148427ec0ac21a4
  | 5, 0 => 0x7db209e07d0325507bc19af079b986207805d560768f41206d51c8606c5a579068c4da5067e2edb06641905063ddf8606167a3f060c7044060a293c05d140a205b0908005aa645405750e7b056940f2055b9de5053496bf04f2711604b4f4ee0499b2b70457cd37045263cd03f7a25603f7888a03dc8edf03c7ab6f038bc53803506eb90347ea59034256a0031c5488031b185f030def3402b8873e02b7762602ad26c90293c01102937f730269c72c0266218f025bb54002597d82023beafb01f9542d01f6885101cdc34701ab02b8018c35d1016d92120130cafa00cbfe6700bd834b007d6894006a4576006938f3004777600027d02d000f134a0005c32e
  | 5, 1 => 0x103ad62110332667102bb0fb10280dbe10223f121008e5430fd3c41b0f92484a0f53d34f0f34867b0f1e12040ee3af960edf78460ea204b40e96493d0e81103a0e2dec2c0e0eb4630df5eae70de605200de4fe240de343b40dc07dda0da567fd0d8b015e0d85275b0d7096180d21146a0d07f2460cce44630c9c3a840c94a4800c4badc00c39d32b0c2065f70bf266b10bdfbb5a0bd6cf7e0bc4bae50bba75490b56b22a0b40a4a20afd8b6c0afa46780ab221360aa2d8aa0a9a26d40a90405b0a747bbc0a72532e0a5b768d0a515767096d2ed80955f63e092fe14e08fb5dd408d81a3108cb545308b32e120873633a086a6b32085ef4fa0835b91307fd7e33
  | 5, 2 => 0x185e4a18185c2ba4182aa3891808b74c17f1b4bf17b940d617af73e917aba10017a54eba1786785e1780e743175c377a1706603316f65dbe16f130b016babfbc16ac706a16ac5fc81694e8a416719e38161abe4116192a7915f62aea15ef2deb15e7bdde15ce4d3d1572a7d6154baf73151297eb150f8b95150cfd6114ee523514bea91a147f4dea144dc8d5144489bd144232ad13ef343113eadcaf13b26aca137b7ed7133091d7130cd2d312e16d8a12df916812d5e94612bc918812a1dbc5124d49e6124cc40c11d1effc11cd02f611b4958411a8b24d118424f9117bf9c910e6209310df571610ba59db10b3ce6310b2e77d104ed4881042ab52103cdbb4
  | 5, 3 => 0x1f1c91ad1f16380d1efa96a41ef361bc1ed5904f1ebe6ea71e996f3c1e7a46cf1e5ef0821e56bff61e46faee1e33f1491e2753bb1e2499401dca69d81d965ba31d87fccc1d85073f1d3bb3c01d24551b1d1e243b1d19b30a1d16262c1d03414e1ca1309f1c98b12d1c8e51e81c7b03841c6bd4951c1f8be71c14325c1bcbec2c1bab6e4d1b74e0981b60dd7b1b50d57f1b45cb371b28fcef1b1b4dc01b1ad9351b0e362e1afbd4031ae126f51a998aeb1a70eaca1a6279dc1a5e74e41a20718f1a01e2cd19ec487d19db30fb19c700ec19c00d4319bce39f19ab081c19a4df8919a49647197a615f194e664b19457d8f193c6d4518e78a9018a6ebd11873a5c8
  | 5, 4 => 0x266f79af265b2960263f7ffb263c77fc2602577f25d4316025c4776a258f1cf3258b78d025668513254918ad251f240a251cfb7c2515df9724d5e82d24cd12da24b2e99024a5a36c24953d87242ac0d523f5406423f295cb23da19db23aaa9c52383b4b823831eed235c04c7233d5e992335f9c62333f297232d24612308bd9c23063fb922fe247322e9166922e523f822dfb86e22d32bc522cf3bf0227a005822281c8c222436d2221fe1f621edf97821e42c8b21d756de21d19236219c7533219347d2218867c12146f49c212c08a720d0d5f620bbf5ec208129662076bb91206c7e23205b38ce2048fdb91ff66aa81ff081561f8d8b611f87dcae1f3cd7ca
  | 5, 5 => 0x2f57987c2f3c7e9f2f1c8dfd2f10fa6f2edc11562ebe59382eb95b3e2ea73a722e86df7e2e77a7cc2e5c81ce2e505df92e29f9062e29117d2e274e6d2df0b5422db8e0222d594ae12d57fd142d1e777b2d1b6f8b2cc42af52cad490d2ca7ac082c4550c22c277aa82c263f542c2464ec2c1305e02c123da02bffd1ae2beff4142bbd94ee2bb6a7392b01b9922afc37a12aeb26de2a69f74c2a18bc0b29f0ad7929e5a4062958c06e2946a5882921a13428d3511a28cd675b288871c12886141e2879d38f2851bb172815436b280aa6052801471d27baacca27b9bfe127a18a65279cc56a2788491a2776e4b9276b084f2749be55272e100026c405c326afbc26
  | 5, 6 => 0x36603a8236477260364724a5363dee9236348a50361d18313608384335eb5fdb35e5a3c735c9b22535ae62ac35aa0d2b3515cbe43513faa0350fd7a73501762634a36b9634a1c9a63497f5e0349643e5347c7f6934594ef53444fd29342eac0f34224aa833ef2d0733ed55ce33b811363393229c3378be93335659d632f3ca5832d2a19732c033c232b45396327dc574325c7958321615ca31f014f731ef74de31cfc9dd31b880d4317c0cbe316b436a316901b031614e75313459f63126cafb31205e89311bdd293116ce6331142bee30cfefef30c30c703055984f305337cd303c36fc3020bc0d2fc3d5952fc1ad942fbce9b12fb772442f9d3c232f7dd14f
  | 5, 7 => 0x3c04827f3bff13cb3bf1ae723bcfa4bf3bbbb1243babeeaa3b8aae1f3b51b00c3b3866023b2b633f3b17261e3af2edce3af23d9f3a9bab1b3a6dfc4b3a5e12073a2a5d5039dccaf939c95c8b39b31a3139ae2e733985d7f439757da93963ffce394ef6d7394acd753937667f393738e9392f342f3901452d38f0d1d238dfd3d638d86de838ccecb13896346d387948d038748005386d94d93854ddcb385181683822e88937f5029c37d678fd37bbec9637b700d337a7ce7b378f862c37896bb5377f8056377a15c93778b846376278ea37600d723756f5433749af03373310223709acd336cc571236c3c6f436aae7523682da103681862c3676c5ee366f3437
  | 5, 8 => 0x44f55e8944f1175844e57be544c491d644b9308244b62fe7449478974487a3ea4478e54a445aacee4436fd5e43de997843ba909643abb0e14393fe1243923f464366fbe143569ac4434b9f56433db3aa431d72e242f79b5f42f10b4a4282b0034272110b4258dc2a420b317641a9bb8f419d5a3041812e9c417e67a541400055413b258d411427d840def64140c1234340aa87b4408f947740779f46405a944c403015f9402e27633fc5f61d3f965d743f6c52513f4f968e3f2ea8d83f0cb6f93e8d6d573e358a643e1944d43dffdb673da23bea3da161773d9d50993d7916ca3d308d213d1b99c33cf4bd783ce90c383cb8018b3ca03e133c6c4e583c503c9c
  | 5, 9 => 0x4cc09b9d4cbd91564c8d492a4c630ab84c5c8ce34c5ab9024c52a2174c4668df4c440a934c24b3264c22e3af4c0d2e4e4c06f15e4be278704bdd19704ba1a01a4b88c3804b6449454b362fe64b0671264afb293d4af8a1b84aefbb454ae805bc4ad8c72c4ab8d80c4a5e0ba64a489be14a281f224a2260fb4a08840549cb161649b4806049aa2ac549a10af3499c53574989e1e44978d7f5491b31a948feb99048e3023f48c42f1748abbeb748a8618048463e4b482403e147cb901147c8597b479aa964478840fe475d61fd472e25f74701397b46d4f6b546c07aba467a391146682ef8463ce9e746256980460f80de459c48f84538f198451c63c6451c49c7
  | 5, 10 => 0x55ea0a9255dfb57555afa829552c60f55526e130551fd88e550d7fce54db156a549224bb542f50bc542a47ec54123f0853f9558e53710f335366faa3533586df5324512b52bc95fd52bb59b152b9fb645269502d526694e45228b30a520c2a0352085a2051cc0fb7516bb42351441b2e512a4d87512837e8510ab9ec5103362d50c35bc850bad95d509cd951509a5e695096cd74506096cc503dc056500e997f4fb825514fb7d68c4faf070a4fac9bba4f68853e4f6731104f096c864f07ef164ef2d14e4ee7f4174ee47eff4ed383dc4ec2b80f4e8221ab4e6adac84e63fcba4e3a06864e3987eb4e27ba2e4e1cb43b4d6aac0d4d4285414d2dcd814d030b48
  | 5, 11 => 0x5ce87beb5cdfe7535cc52add5c9d7dcf5c9b4d865c8c02595c5389e35c3542cc5c18f9775c02e3db5c0134975bea1d1a5bdf327f5bc4b0fb5b37eecf5b35c6415b26187d5b12c7a45af4e9455ae693055ad67d555a914d405a75b9f35a7278f85a67580859c16e4c599be9b2596aae995945536b5914d73358f770b158daa7c758ca7ade58ab1b425889f44a5877a65c586dd73f58636cff5859df6257e516b657c1656557b4a74157af15f857abd11d57771f1b5770c4b9576b5bad5753355b574adcad5732b57e571e62d256ee732a56dd992e56cc448e56a75c5d56a02b65567ec57c567592ac5674039356579c51565104f65638271a560f685055fbe9e5
  | 5, 12 => 0x6287542f62868bef62483bd8623bf27d6208524c61f99b7e61ca8d7461a7eeaa61a57d5b617fa001617e4acc616ed907616e962e6142700a613af937611560ef60d4e69460c9f79860ae5f4960a6add36085dbc9605a1dba6009783e600498345ff6c3675ff6031d5fd5b8075fd498585fc916445fae663c5f8d284b5f8d01d85f87a8485f84236f5f5b99d25f5a4d3f5f4b3ca75f4048c95f0b55015eebd4795edca6035e9739905e8559155e55b9685e45d3d75e407e805e37567c5e2e0e305e17787a5e0bbb295ddbd00f5d9cc06a5d9b5d555d9809c75d6ad59d5d50597e5d3e615b5d2c0bfa5d176fcd5d1695eb5d13b6025d09fc465cfd00305cf50da6
  | 5, 13 => 0x6aba946b6ab5b4756a943b576a790c3f6a12a0436a0382f469cbab3e69a27640697ae3ae6961c2fb695465956917e571690a8d2c68e113e968df591068c5790868b9bab768afaaab687803d36875e0d8686c1300683f5c75682deb01682842126827ab4367cde89467b403ee6768fcb0673c8463672b3fa8671f8e176708e3db66f36a5566dd2bee66d2367166a781df6663bc8b662d39e5661fc040660eb22b65dfa76e65c9285e658953a56587c48c6579f9ac65730111656e92de6543d38f652653e26518708a65036800650329d064b0a154648591fc644f430a6438b26f63ff224663fb4ebe63d7f04a63b2fbdc63a2d9ef63778ad2632a5a896308dc12
  | 5, 14 => 0x7321e0de730b7e8072e4d0c472d3a90672cb48ca72aa997a729a5278725c2a79722d2dea71dca6e8717a67e7716d0c6471668bee7154a1ab7142df6d712822f77108f89e710075e970d7f32570c3a03770a98a6170733f21704f9a987041771c70242e796ff587026febbcb16fe9cc106fd3daa46f9273de6f6424046efe1d846ee2c5ae6edb88066e9c5cdf6e517c686e2466666ddc0b7b6dbd709a6da67f446d815a236d7a716a6d4221916d1f35a16d1c736c6d1724e36d15a29a6d052ca16c988e786c91e6916c3d0aee6c14781e6bd4d6e36bc02e716bb261286ba18ece6b9d187f6b7353806b001a296af6e2436af269be6af1cd336ac3f8ad6ac2d9f0
  | 5, 15 => 0x7c35e3c77c16fc087c13fe877c12f6b07be7c2fc7b8cf7e07b6c9fc57b352e8b7b2b91ef7b16f35b7b10a8537b06329d7afbf2397af6c3b07ac65d3d7ab279907a8b83507a806db47a582eee79f75fd979d7b9a67992689e7984c133797b68a47977217379765f3e7967c036793bfcd57926894c78e26b677890515478826330786eb72e785e46d8783b5c43782ecfc5782cabdc7823023e78204e257815f3f67807f2bd77f31a0977b63ec67777156576faf97576ebca8676dc54b476c02609768dbd847684c57076781d307626f41f7618c11075fba60575e0a0a075d1d1217569191b74fc4aaf74813b387443f97a740477db73e5b4567353d041733eacf8
  | 5, 16 => 0x83dbd9d283d8b65f83b1f3e5836a3c4d8361d5498358041c83511de18341fd34830c4139830a5b5e82fe71a782c26ea882c244d982aa6630829cf6a6828e6b3582791cd8825141b681f4e54581e313a281dc5db081bcad2681b3d79c818edfeb81780885816380e68154056281162d9481072db580f3d35880e0b96980d33fd680c9bfd480af98a180a3c479809b275d80590adb8052efcc802f39b7801559427fe8f7307f95d5887f5850537f3c01b87f383b017f041a767ecbd5647e8298987e6b3f567e5120317e391d507df8c8b67dcc62317d8d03ee7d690c5a7d63f1207d0cab2a7ccf0b1a7ca077bf7c9b141a7c96bd1e7c90e31b7c3f5fad7c3f37a3
  | 5, 17 => 0x8e33fb738dcd842f8db3136f8daef2588da52afc8d8b42578d64e12a8cd8a5a88cd1af488c7cb51c8c69bc8e8c3981a38c256eca8bf165c88be797bb8ba879cb8b9cc7cd8b848fa78b4cecc78b43c5c78af7ff4c8af4f38a8addd8198abc2ced8a8f2ed08a39d4878a1956038a0ae4f589ffb12889d4ac7c898741a68904e86888f79dbd88e9d3a988d053ea88c89f5f88bfb82b889ff7f8887f5fa987d1c8058759e63e8739f8568714730c86d0ae9886c4fc9686ada09f864051018616027485cd6c228594e13585947f53857d59f88562414e8547d22b853aeb3f8527cea384b65c26847c77de844cc42a844b6a5484372561843249a18419a881840254fb
  | 5, 18 => 0x95dcf33595bda07495a96b1f95a5cc9d9596e7eb956a2f5f9550f45a954417c2952d77c3952cb7ee952334f0951290bb94fd4ec994ed09ad94ab002e9497349094937683947240d39410476893bbfa4893abba66934da1ad9327d44c9300f9a892f388e492b4184b92b2dd3392aea3d992ab053b9297496e9286c56c925ef4549249730e922dcfdc920c83fa91f931c391f4a03491e758ba91d78eea91b859a9919eb20391865655912e87f690f9b53890d993fe90c7989590b8671790946558904abb1690116cd58ffd6eca8feb91488f98a57d8f95c1d58f9570a78f93f0918f41b4968ede200f8ea5022f8e988bc48e4e61238e3f29948e3807278e350c48
  | 5, 19 => 0x9d7aecd69d71bcff9d68a03b9d35b24a9d02f0129cf6d8969c85a4389c7c504f9c503f199c36bbe99c248c089c05ce629bfa6a289bc821af9bbff6469bacb3299b9a467a9b837c169b657cbd9b5421169b3978a79b3779419b2376729b1f043a9aad2c239aaa08739a75f9c89a6a558f9a5327d09a2b5e629a2988d499c6e4f599afac0299aa5252996ae68d995c899a9921a6d799156fc8990b0aba9903374698ff1ae498e591be98db6b0d98993ac5987ca09b98571377984383aa9838f87b979320a2976743c49766f413975ac2a39730c47a970d5e4a96ffea6196ec444996e9dff196e37e0e96e1eef596c587b396c1811a96bd1cff96b849a295fc1895
  | 5, 20 => 0xa4bebc08a4b9bd67a4a43940a45e1a2ba4599ddaa431b149a40b7f02a40af355a4009553a3fb9d97a3f418a6a3d59270a3c67124a3b336f5a3a340d6a3a1ffa5a3903ed1a389fb01a3746059a36e92efa35ff110a3555282a33eb7a8a334fb42a31f4a7da2f4fabda2f3ed33a2cc2e25a2c62570a2b1593da2aaffc1a27fa5bba279f194a2514dada2484f6ca2347cc0a222a32ba219ef0aa20bdd5ea1c7d944a14070aba1389ebda11e9893a1020687a0f3c72ba0e562f0a0e3dfc0a0d0013ca0b2eb8aa09a8239a0619e99a05396cca04a8fd5a00b32ad9ffd09e99f8f9a359eb9ba3d9ea931a09ea348079e6f3c549e67bc049e288b949de36d3e9dcde394
  | 5, 21 => 0xadac6d3dad807521ad769d72ad6018d5ad222cabad139652ad009dceace45c41acaaf650aca81590ac841211ac83bb19ac6e3a62ac34498fac1f6d67abde87b5abd0fb53abd0f436abc06752ab8c2ee8ab638d04ab287fcdaaf4d581aadc7197aaa6aefbaa7e6c28aa3feb4faa3996a0aa3717a7aa1ee908aa123b3ca9e72701a9dbced0a99e36cfa986c35fa9048219a8f8c001a8d6bf1fa8b0a447a844ba00a8270715a8127a69a810fdcda8093b41a7eaa1fea78c271fa763f1c2a756d011a6fca88da6ea4044a6e5af6fa6c65d3fa63a8704a5fa94c1a5e43f36a5d607aea597c99ba57d1fdca577d252a54d43b2a549aa52a543c41da5404610a50e0bf3
  | 5, 22 => 0xb6ba3396b6a02a5eb699b02cb698a855b6784edcb668550bb64b134fb61ccb66b6113fbcb5f05771b5ef8ae0b5cd3069b5b5bc32b5aea74db59c7568b58ec1a6b5267b47b4b44a28b4abcc26b49b635db477632db4738c79b469d263b46143a1b41bdfa3b3d08f6db3cfa18ab3c53155b39194c4b384e4e3b3650833b32cfb51b304fe97b2dee3bfb2b8e6efb294892ab292fa11b27692cfb22829c6b21bcdc2b20d68d2b1e0b9a4b198aa64b1702588b0ce6d5fb0bc1d0cb0ad79dbb08e7697b059fa25aff64c68aff3bb96aff2ec2eafa6d721af5f6e2daf46737faf178664aef52fe3aeeba1eaaedd8353aea21934ae9a7a5dae8e567cae8c0102add7b0a2
  | 5, 23 => 0xbd4a783abd39b739bd2a7642bd139c61bca4d247bc9a45debc66ef02bc4e82d8bc3ba84abc25ac73bbc88628bbaf95a5bb8ec004bb4801a4bb2e035ebb1d4526bb195ab2bb00694fbadc381abacfd5eebacee83ababb90b1baab73b0ba896e2fba7ef112ba6e339cba483c9eba3f14f2ba20438dba1b872dba011e4ab9ee18f3b9db8fc3b9b7a759b9ab4b02b95ef2bdb93842aab93713f3b921b422b9166a2ab8fae7fab8e69ddeb8d6d1d6b8c986b0b8c8b9d5b89ac606b8885f16b85710c0b80f843bb80638f0b7f3b464b7eebdffb7ad5e91b78a7be3b763bdefb751fa0bb74e93d7b7484ef4b743d2cbb72edd46b720c5bfb6d6113fb6ccd5e5b6bb0e07
  | 5, 24 => 0xc63eeac0c5f6c5a0c576411cc55c42d6c5464716c542c5d5c505a924c4ef6faec4e7365dc4c97d2bc458eda6c42554adc40b0176c3c26647c3af2456c3a745c5c37d49cac36bcc95c34ce748c3456ef9c33fbc69c33a39f0c305114ec2fd7277c2d46b3ec26b47a5c26a5805c2578ec1c2447edac1e0cdf8c1d9958cc1b63615c16395e8c1257cc5c0faf906c0eb1a5cc0d16b16c0789a93c05a8a25c0491e4fc03ec8b7c01a30f8c001b55bbfee88cfbfc39470bf6c528cbf6bec0cbf55ea1abf446062beec16a0bee16442bedb79fbbed11bf9bec49f4cbebf0b93be56f1e5be4c4d1ebe30da4ebe103466bdf3afd7bde67c1fbdb5dd80bd93a385bd851cbc
  | 5, 25 => 0xccf0f714ccddef78ccdc206accb38181ccad7611cc8c128dcc85ce39cc635df8cc494c41cc40ac2ecc1b5d94cc08fdc7cbea0be8cbd12874cbb72769cb9ef405cb97be19cb90c89acb5f45a3cb4ccc3bcb4c11d1cb3a31e6cb1959d4caf235fecad08842cac372d4caa75e71caa34fc5ca818105ca19bc83ca182c42ca00a505c9e30bcbc9d95b21c9c7663bc9a893e2c9729fdac970be8fc916847ac8ffc2ebc8ed4b0bc8e055ebc8dc6b4fc8b85ff7c8740738c85c016cc851a1e1c850fbc7c8493909c824a694c81334e3c7c1e2fdc7bd1df2c75d5535c7234608c6f83debc6e2ef2bc6d98ae9c6c399a7c6bd5995c694ba45c68ce752c65fa8bdc65c0fed
  | 5, 26 => 0xd5cb80fdd5c06919d59aa350d541b7a3d5327dc7d4cdd687d4be9f99d4aeeb1cd48d3964d464ad75d4624ab1d44fe6e2d447fbfbd412751ad4006caad3e7b627d3e23b3fd3d365d7d3cd5c4cd3a7587cd3960be3d37d1b5ad33acc35d32203add3150e8dd2f09e9ed2e6b6a1d2bb5234d2a246b0d2831526d23311bbd21b609dd2056354d1f69b9fd1e82c37d1c55ad1d19247afd170b104d1568070d138dbb1d0bb26cad0b8a678d081840ed055214ecfbd835ccfaaf9becf90fb78cf8693d7cf4bca8dcf12ed91cef798fbcec54f3cceb06d60cead46cace5c465bce52c4face39467bcdddc503cd78f9abcd78a827cd609298cd539ef7cd0f7d80cd02aab6
  | 5, 27 => 0xdd69f2a1dd5dcdb6dd596f9fdd4bf0a8dd281567dceb4769dcd6ff52dcc6ceb7dcbc4388dc4d8ae9dc2c6b03dc23b67fdc215e5adc166bafdbf7788bdbece5f8dbd7b066dbb8d7c3dbb2bbfcdbb21419db71a258db59c1c8db58b4a7db39cd05daefdf6cdac1dde0dabe1ce8da9b5545da9926e4da941b16da7016afda3e5bd2d9eb58afd9dcfa25d9bed818d9af1933d9829d19d95602ddd906d2fbd8fb9e0ad8eb3ee4d8a61869d8995dc3d8973bccd894d366d8642a2bd84163cfd821faeed7f915e1d73dbcf8d7376358d715edb8d710d90cd6ba86dbd6a776f4d686d6b2d6859b08d6840f3bd677eb41d62d35d8d618884ad5fe8a04d5e3a486d5cf7ed4
  | 5, 28 => 0xe62c312de62b50e1e61dfe1de61b2570e606b535e605b306e5fb77c1e5c3bbb8e573d66be534325ae4ec5c60e4ea4329e4b4aea0e49e5627e497ece1e4791a88e46cd8a6e45e6954e3f68882e3f4952ae3d79ca0e3d78a03e2a130b4e28d2eb9e2546cbbe24ae383e22d9c9ee21d2f7ee1d7de53e1be19b2e19f45eee194e32de17d39d1e172759ae14a28fbe144f287e114e406e1059765e0f4447de0a99d0ce07247aee060e54de05b7550e04ef268e02c66a4e005695fdfd76c23dfc7c81cdf7e4d01df77fbbedf4e4377df18c427def088b3dee2e98aded672dddeb23f92de9dfa67de86c8b8de814f3cde70dbe1de61d8ebdda4f1e4dd8c372add7e6798
  | 5, 29 => 0xee25eacbee05c97bedfd1847edf5aa0bedc76a3ced9438caed3102f2ed0a99f8ed06bb5deca8df88ec9d137cec99bfb9ec893855ec5fca7dec3ceee0ec2a0a81ec1085feebe9c80aebccb003ebb46725eb99e9deeb79ab29eada6732ead4371feac3f8adea9071f5ea902df2ea551263ea542e7aea4daca1ea132764e9d0b5dbe99f560fe9874691e9587a6be93d0874e90c0839e90a35c1e8fd6d48e8b5a9a5e8b0b0b2e8901c11e884469ae8796babe87763b3e8330960e80c8b4be8016730e7c60dbce7c16157e7bfa2fae7b10cf2e7aab690e7a42f9be79c99c5e727e236e6fd3ca1e6a87266e6a564bbe67dad19e66d890ee64b2451e63bf487e6364447
  | 5, 30 => 0xf4b1ea82f49911d8f496dc58f462e6c6f3ccb302f38da53cf369e469f333b5c6f3256441f31bf220f31838b8f30e10bbf2ff3549f2dcc265f2c5dc4df2b9e406f2b44ad5f286f174f25e34d5f22f3d77f1fdbdbdf1e739b5f1ddacfbf1dc96f2f1779d5ef147be63f10648d8f0f40b42f09491dcf08f78fcf05b73d0f0599059f04fde12f03d9665f03b6dd7f022270df021cdc1f020918df0150e22f01047d1f000c315efe49328efd25204efc40db3ef930a66ef8e0930ef8b7dd0ef7c7395ef7ad23bef78208eef5fbca4ef317dcbef211502ef16652aef082cabeefd14d2eed30ec9eebd1d68eebba414eea19148ee9e0c77ee8d04caee8ca8ccee5f19dd
  | 5, 31 => 0xfe3d3118fe21f596fdff64f6fdb55241fd7adeb8fd5a1ce3fd466b04fd3d8f11fd3d7512fd2184defcda5bcdfcc763bffc95d30efc4abcfdfc3dd836fbe82b09fbd02e4dfbb91a36fb7946aefb77a0dcfb70f9d0fb3d7ea3fb348850fb2ecdecfb11e436faf7c734fac813a7fabdb874fa32a0cbf9f03d7cf9e1b065f9bb0dfdf9b9bd48f965068af95d85c0f9222f41f8dfafbcf8d8e1a2f8c1616ef8be1c50f898ca91f8986d60f8894918f82f369cf8290d25f81d361bf77cc340f75fdfeaf738d970f6eca0a7f6e591c5f6ae3550f6a8fc63f64f291cf623a794f59f0c57f58ea38ef5558793f5533f5af551b86cf5234975f50f1fd4f5094ebff4e0b4c1
  | 5, 32 => 0xffd761e1ffc03c01ffb48858ff372f39ff243ac9ff0ef439fec51bd0febb616dfea9dab9fea810a9fea3bdfdfe72f12cfe6dc03dfe6be69f
  | 6, 0 => 0x64532380642b826063becaa06289bd10618b573060de89705edd5e405c8e85d056afecc055dfdb30546449e051e6fe405011d9904ef4e1e04e6b6fb048f49570489c3900488fe39043c24ca04362bd2042443e503d1223d03a5cd2f0393932f03732ac50370045703600225033f226003370b75033350e503074d0d02f920e902c182ce02b954d602b3f8ad025ffa9d025dc5c7020915cc01fab9ea01fa3d8c01e69cb301df929b01dd84db01c65a8d01c0ae8f01b7415d019d2ee60179d11401718bbb014275040106ca5900f7b9a500e9e49100bc2d0d009ec55d008e94230074bd00007292a10067e1b80032d15c002ae3a6001d64ce000301880000846c
  | 6, 1 => 0xa9e2b260a9c9a5a0a921cc00a8a0af50a6110d40a60b3610a4b64010a09a3300a03e2b509e2bbbd09e0b95109d8b44d09d84c9c09c96b1c09c947b509c8a89e09c6edc5099736970981ba14097b66250974d4bb0942989b0914dada090d6eb40904989008f13c0a08ef343008ecc37e08c7cfc108b8020508a59c1d087b0db00871e9ba086a275f0854358808509165082f0e95080ea58f080bfcbf07f93d8a07f5eb1507ef234a07cbafd707c8b25707c4c0a307c0faa8079f42bb078142af074b16f90736c0620728aace06f4975206eb4e7b06db364c06c5a29f06ba4eb00696a89d0694998f068af35a067090140664df170653eb54064e7db5064cee9c
  | 6, 2 => 0xf67519f0f666dd70f528fb00f47d65d0f39111d0f14f6730f0bfb1b0f0a69570ee251b70edf0cf20ebdb6db0ea7aa9b0ea5cec30e90235e0e8e13f90e3e7d720e0d4f5a0df4d7b40ddb4a700dc0757b0db03f730d96395a0d94723f0d8cb13a0d6be9a80d59fc0a0d58dd070d4569f10d42a7d60d36fd6d0d356e540d1c90780d02b7ca0cc8b49f0c6790470c660f320c5a7d1c0c3ac9150c3676e90c1535fc0c14f5d50bf46c9c0be223f90bdfbb5a0bdd918e0bccc73c0b9dbf440b9d492a0b768e190b60ca540b40bd110b0eb14a0b04c0d00afd82840aea6c850ae759fb0ae321810addd8b70ad595070ac433dc0abdd0c00ab33ff30ab2c1070aa74b43
  | 6, 3 => 0x1406f3c513f6e81613c5f32c13c5760f13834a291381e72d137692ce1371127813706bb7135bcc22134998b91337f3411319ac2a13106027130cd2d312fd38ce12e4fa6812d69c4612c32c8312a81bdc129dfe4512564ce212554be812443fab120a81db1201859111f9599011f7310211f700f711f3001b11df79ba11c4836511939de6118a288b117fcf9b1149d73611294ff41114d9cf10e9d43d10e5309510de97a010d0c2cf10d02a8710bb6f59108c470f107afb551072f013107171411070a54c105d5473105287fc104bb8b910347c51103326671027e66310273c721008f6b60fe263470fd85a010fbd7c770fa26bdd0f8f0b660f85a7240f7afd40
  | 6, 4 => 0x18aef6d218a697781867c24b1852ff8c184b0c351826d968181859891813da52180e40ae17f3b30d17ed5e2717ed04ab17e28e2a17d9079017ba99a317b54efa17a8e1701796de801792c8a71754a7a11743637d17279dc917273acf171bb45e16f24c1216de33d816dbe4e816cae2ff16babfbc16b901b6169dd8d3167f9671167e3227166c11a6162fa605160cc7a116039a6315cb88a215982d79158f09cc1577f7e3156fc928155fcfbb153273ac152b4567152a45d1151f252714ef78f114e32b0914e17f6b14d7b51a14a74cdf14731b461469b9c61463a74f144f3efb144ed87b144dd23714471d4714349938143340301424f7351422cab9141bd575
  | 6, 5 => 0x1d8beb3d1d6c0d851d6a6dc81d3bb3c01d39514a1d1b180c1d11a3431cfb933c1cf16bfb1ceeb5ef1ced24fd1cd6d2541cc248731cacec851c9ff0f71c98b12d1c9469691c838b601c6dbd031c6200b61c57d3141c53e64a1c37d7fb1c27b8bd1c204c9e1c1d492b1c15f5f71c06c39f1bfe96631b9dc5711b97d45d1b80a4821b716d8c1b6fba831b6957791b578f6c1b4ac88a1b3ab03e1b298c871b184b811ae9aed11ae38ba41ab6e36e1aa12f8b1a9a26e91a937f741a62bbc91a5220ca1a0e1e0119e98d6119a49c2e19a49647199f3940199abba7195c54d81949af1519435912192ca536191b5bbf19142d2018fa2dda18e7cd6b18daaebe18d347fd
  | 6, 6 => 0x2308ee3622fe75af22fa79c022f8e17c22f7a82222f10c1322e523f822d6efac229774ea229547492290e4462243e26922149fc221ed36e921dcc1cb21cb459b21c51df821a8620b219a1dd321975b1f219347d22180da6d217bff2c2168b9f6215f04ed215b2480214bc1e12115b8de2104986a20b0149c208d15ff2083c0cb205f4d0c20462c59204089a82023966d200ba569200041441ffc4ecf1fea7d9e1fc57d471fc156e81fbc84251fb73da11fb544dc1f9db1c61f7108561f55dfec1f3338981f2478691f16380d1eed030f1ee0eb801ea518591e99fc651e8bef141e8abb0c1e69702e1e50a10f1e3bac671e29e5df1dfa2eb11ddb2dd71dc1954c
  | 6, 7 => 0x2877e84c28526206283a925227b640d827aacd0c27a80995279535542768122b2757a87f272d6b772729d2b42726249d26d4a99926cf288c26b8440226b54792269c95862683fb592674ceac26658422265255f8264f9a5c263150fa262f66e0262e66162627e4cb261dd0b225ef6f7625dd5cc925bff16425bdec5625b95ee125b71e3c258c480e2583c699258255562580c63d257b7e52255a75d7255006622535f11e251a9bf724f7decf24d5e82d24d52ca624be2f9b24a93af3249eea0a249b183d2467bd3d2463b434243c5d7924298d69241187eb240d8b8823e995ff23d2dba623b9513e23a1d14b239316582346e14723423e9a234103b5231c32ea
  | 6, 8 => 0x2e917f212e7832002e71161b2e66b1202e3fc7632e2a0b3a2e29f9062e2044852e16c4ea2e0d60a82e0794482df2853f2dee809a2dc155d02da8395c2da5b6192da2906d2d93b3292d4a72622d49553e2d3da6d82d2c60c42d25d28e2d25c9cb2d20a0642ce6ec1a2cde55712cd7b5262ccea50d2c9d616b2c56ab272c444ced2c3561912bf9d69a2bf1e0f12be4164f2b8bf5ff2b76c3852b4880a92b4376b92b42ebdb2b3724822b25634e2b00eab82b00d0ed2ae8e1392ae745dd2aca1db42ab52ec12a7db65b2a5f920c2a51d5e52a4be9df2a01ccb429ec7d1d29b1b3a029a354c32992f3a6295db26d29514a4f29215307291f354b28d3472a289e87ba
  | 6, 9 => 0x32c439b332a50cd23287c029327fc01f32559be53225ed0c321bd09f32100236320ffb4d31fcebd231faa9a731f6994c31f511b131c325da319d99df317d792b316e5f793164d71231623b2a315e8b563152f94b31255c9e311bdd29310730f83100485330c6730730bc230430b117c630a9151d308f182f3084056f307d14e53071309e3054cf76304ef5733020bb00301e1516300af2aa300575482facb0e42fa170d72f9634912f8fd72b2f85b4322f8020792f7dd14f2f69e63a2f61f1a42f4d60c62f43fc842f43804f2f30798a2f1339232efbc28d2edc11562ed783672ec602422ebaf2e72eb518e42eb067292ea791052ea08c7d2e9aa8242e9a8ca6
  | 6, 10 => 0x36512b28364af261364724a5363dee923623390136206b16361ca45f35fd592e35f3e15035ed8d7c35e883d435e7b92135dae29e35b5e6c5359c7ee43589aed43574b1753571e9f4354f30d8353ed7d835307702352f2a303522a77035221867351d09463515855535128af234fa32fb34e36e3934b5192234a5ac4034a009073497bce434868e873482e162347522d43471ea7c346d1ceb34637c9f34608360341abc95340a509433eec38a33d80d6533be143a33a3cea33399ef5033937db833935857337ede23337cb595335b0542335659d633531344334be3fd3343e39a33318efb330dcd6532fcf47f32f867e532f3a6de32e2b45332e0fbd832d3405c
  | 6, 11 => 0x3bf165523bc056873bbb7a843b919d283b49ff043b06aa033b0438f63afe11df3af41d133acca65b3acc6e253ab073193aa6b79b3aa316733aa0dc143a9e064f3a88b32d3a830eee3a707baf3a463ea73a459bf13a3bae773a3a53b33a3578003a33b4c03a01d00539cc69d739ae5ff139ab20923999b5dc398e074e396c74f239589ce03940cee83938a8d5391cb61638e9325f38d53c2738d448ec38c0c70e38937b9838789ff438584ab2384df7613847ea4438338c0537f60e7237f5029c37d678d437d3d8fe37cc19e237b4e29a37a7ce7b37a18fc137882dd7376c07f4375e32e03758a0b83756f543375465d037540943373e91593737592a36d177ef
  | 6, 12 => 0x41e99b3c41d5e95d418bcbf74188c1e5418216ee417e67a5416c24c4416b14154169a65941408743411f2e6e40fdbf6140f0ad9840e41a8640b2036a3fed4d073fe951c63fe00d1e3fd9bb9f3fd749383fbe96a43fb4d4913fa421893fa373bf3f7692da3f63e2d23f56d1093f4a3df73f40ca6a3f1826db3ee601e03ee20e913ed16e1c3eb949263eb578493e87fac83e639cfe3e5633f33e4f75373e494bc83e2b7ed43e0d4ad33df8dc6a3decb9903dc9c80e3dc7409c3dc197cf3db884113db5aa9e3dad1d9b3daaf50d3d8e4ff53d67fb903d5665d53d5453633d308d213cff9bb53ce90c383cc996263cb364993c94afaa3c6b10cb3c51ff7b3c22e08b
  | 6, 13 => 0x469950434696769c469194cd467eb2554666bf6e466697ff465fe3ec465278e1464b51d34640e2b3463ec612463eadf046261df44622d3ba460249f145d2b7cb45d1715e45c45f9545b7cc834593a9894585b567457cf5224566bae3454c0a154538f198452392f2451864d144ce56ea44bd03c344b9308244b7c79044b6342f449d5b74449acbaa4489945a44686d6244674596445f6f7a441f3da143f9deaf43e3189343d192ba43ccde5443a69d2243951abd439294764384dc3e438377cb437f985343442a0c43229e74431deb01431bf37d431ade2a430183bf42f3721342f19a6e42b31ab6429af6de428d03544255ca4a4220337242110b79420b3176
  | 6, 14 => 0x4b64397b4b2f40834b25561c4b212b554b1eed104af7a8534af656f14ad7f59e4ac220864aa78e7f4a9023c44a7254284a4e74df4a3a6ce04a210feb4a1de76c4a02a94949c04ff549ac97fc49930d3749902d00498b798d49851081497bb2cc4975830c494534f448fce79948fa91e048f0ed5848e74b9048e2c85248dd9b2148d4e29648c6b05048868f94488141774878c002485729c8485174d3481aad2a481360dc47fe76da47f930a847f675d247f6507147efa57a47e1d63d47dfadaf47d1d4f947cb1b9647c6639847bffa8347bdfd5c47b69bf247a8c8d8479cd075474b5a80472e25f74722fdcc470d064d46f2fd0b46ec485246d2ce2746bb6a59
  | 6, 15 => 0x4fe384424fe311984fdccc6e4fcfc2e54faf070a4fa4d6cc4f8d09c54f887b6f4f6aa5084f6731104f4ba4904f4271224f2a5afa4f1b7b1b4f1921214f13abd64edb48364e64045e4e52b71a4e4f64c94e4d3c3b4e42edba4e2b8be84e1f2d914e152dd84e0f13874e0274d44df889ac4de114844dd79d914dc7e76c4dc0d3ee4db1b7434da5ea784da435f84da1865d4d9f0dca4d89c0dc4d8640f64d513a794d4a32f54d2fc3374d0e9fcf4cf280764cedcc664ce81bff4c9f68ef4c93ac804c8ec1674c8880ec4c7b51494c7936224c6898454c5fb0ae4c52d1e34c3f4af14c2ed2744c17dab44c079e4e4bf12aa94bba0b6f4bb056664ba680244b6e0de5
  | 6, 16 => 0x5553a5b2554f6acd554c256255264770550c351d5501b6a854ea5b3954de52e154bb2f545487e91c5467790d5424eae5541ed8c0540c9c5653cf60ba53c4154553c34f7153bd633d53b9c923538c6ae15375a633534617a15334a877532d61ca531f79575300a78f52e83ce452d626d152b9fb6452ac8b0d528569405267e57452581b1c522a38b65224ec76521de4f25200147151f42ee851b5d46851aefe8d519fbd255181ed3f51760b4c514bffac512422d95107c7d851010d9f50ff824c50ce08e550c9518450be142250b0460f50aa94885076ed48506f222b505e32f450321f92502e04ab502d3f54500a7aab50097d2b4ff9d9264ff57acd4fef6194
  | 6, 17 => 0x59912da5598f691f5972c3fe596861d959667616595e5af25953bb5759300b6559238fdf59062d9158fe586858fdc3c458f6665358e6f25c58d652b458c905b058c4057b58c2679458b1525d58af978458a222a7587fe05658618538581fdb785806bb18580113c757f58c9057e66fe557c0103057b46a9a57a5c4f857a41dad57a2a2bc579c512c579754e8578d8adc578144e1578083db577eeb9757647bd957566a2d573d8064573b97715732a804570f908c56d997ef56bde1a756b4c51e569c8b9056832b8c5682e3735676565b5674039356664a685641e6f05606e48855e50f0855d4bf9c55c6356e55ac98025589407e5587b1655587181b556d1f4a
  | 6, 18 => 0x5cf6ce0f5ce91cfb5ce1921f5cdefe1f5cce308e5cc9ade25cc8b9795cc09c6d5cba21e25c9c331a5c87d3fa5c865a945c7dc2125c7c32f95c5c529d5c5c3bb05c529d945c4f4d8a5c4cd6fd5c3db75c5c34cd135c2e13b05c2dad305c21f8065bc26af55bc1343e5bb39c3c5ba44ac45b80af095b4f406c5b37eecf5b35c6415b2fd1535b26a9a75b2123e05b0f668c5b09d05a5aef5cb35ae4feb15ad882045ad3851a5abe661d5ab570fb5aa3dacd5a85f2e95a6758085a5c44235a53c4045a50f6855a3d037f5a288e665a2757af5a1cc7035a1964a05a1182eb5a03b3db59f696eb59ec8f2e59d8795759ce329359c0120a59b5fc7e59ad90de59a371cb
  | 6, 19 => 0x62ecbb3b62e535f262ac5625629ba23c6294660f623763e462164d6d61e8526361e28dbb61c0daf561bc9c5761af845961adfed061a354cd6169b130614a2157613e9dfc6135a2276122ff87611dfffe611169596103526660e54bc360e3049660c64efd60c0382e60a891c260a495d3609daab86099146460627d45601b1f6a6009783e5ff5b7315fdd295f5fd2981c5fd200bc5fb4c41f5f9423af5f84236f5f60a3c25f4795795f4013645f3ff98c5f2ff6205ee600e35ee534e85ed2d30d5eb2aebf5e97d1415e8559155e7723c85e631b1c5e53fe715e434cd05dec7a235dd20a655dcea9a25dca18cd5dc7f03f5d41bc025d2650f05d0363f15cf80f8f
  | 6, 20 => 0x684073cb682a51de682188db67c398d867c3587d67b4ce0167b2d6bd677af32f6772dff56764071667639fa9672d546967049c81670424d266f7ed5a66e2837366dab5c666d7558c66bb1336669f7d9c666183d7662bd7b866238f87660911136604257a65fb51eb65fa337065d9994165cc978e65b1934865a419ea6596cfe0658ea73b65893dfc65868292655e10cb6554e91f654f3c7a653a50916525e0c6650a0f8a64bfffb66490fcc5648ef21e648ef07664744e666464de7f645b2caa643fc4886432baff6427511e6421cea56420fcd3641d09ba63fc720b63f4caac63b683a563abda3e63932d176370f27d632c138f630f1ff862ffb6df62f72036
  | 6, 21 => 0x6cb199c76ca34cf36c94e42e6c7726f36c732b046c68e0776c51f2806c48d77f6c4691f26c41e7c66c12b7dc6c10cd336c0e97156c0bf1076be43cfb6bd84e7e6b98b3866b8784d76b7b1b2e6b7860cf6b6e814a6b6555916b5cce1e6b5273996b1cb35a6b17bd386afe8b516afb079f6ad94e756ad2e5696acaa0806ac3f8ad6aba946b6ab335c56aad53146aa0498b6a93e6d56a75fe226a694e416a6259386a4e82cf6a3262896a2402bd6a12f3c86a06179069fbe99b69d7a67f698d0c2f6978f28869762fd46964aec269450a44693f6148693aca896925c4b4691da3e1691c4e0068f6c7c068dd3e2768ae632a687537226854efc568548ee6684ed56c
  | 6, 22 => 0x71fdea1371e4d2ad71c0a17871afabd171a3eb717190ce8d7190885571854bc471763d4f717242037168962b713d1090713a08ae7130a46c712ca5fc71237e5070d2825170d059c370a8eaa67017e5a06ffb054f6ffad3886fe9a6886fcb073c6fab8d706f92c96d6f8e96c06f8bb5fa6f89a1c16f841bfa6f7717e56f367d346f2ed5236f20099f6f0c402c6ecf34ec6eca9dac6ec559b86ea1dd6d6e9a9d966e89188d6e79ee7a6e5dbf0a6e48274d6e3b71716e312aad6e1239de6dfd2ce96dccef076db314ae6dae51176da49e146da3b4166d8493bc6d7e198a6d58f2016d5692376d4cbe696d39f33e6d28a1c26d0da1316d036e366cdb4d8a6cd11e6c
  | 6, 23 => 0x787e4e1b7824af42781d3a5d77ee2f9a77e97cf777df626477d957d077b5d474779a3488778f0ba9776446e5775d03f177482e0c773741ff770f4e3f770d051476fde26376d8e6f276c323a676a7fdce767716f77617c20e760057f975f7304d75f6599575f1aa8675d4341275ad197175a40bc0758527c9753b0f2475382c38752a8495752947177507507c74f8dff874f479e974e8015f74a13adf749eb9397480d3d0743e165d741c678f74064f5d73eb4b3a73cf4bd473c8a1b273bb450c737eaf3c736c0bfb735eb978734be359734b5860731dd7b3731d9bc07316c80a7308fdf972f94ceb72ad5647727bc0177251cb87724fc853720ae12f7204dca9
  | 6, 24 => 0x7d809bfb7d692b8c7d690c5a7d674b5a7d64ce037d5887347d44121b7d1a010c7ce010037cdb95bf7ccc48667cbf451b7cad49567c8480f57c50bf317c4eb5d47c40495c7c3f84057c24dace7c1aa7fd7bb6d0e67b96d5a37b8599947b848e5b7b4ee99d7b352e8b7aef6ad47aeca21a7ad3bdc97ac68b0c7ac6224a7abea05e7a914a957a7d45a07a6c092d7a61aa097a56e92b7a48dc5d7a19de637a19252f79f82a8c79eed6eb79d9cce879cfef9c7995d5ff799184f9798ca74e797b96b6797b68a4796a729a794fb1037924cb76790be5057908886f78ff333e78f1ea3878e54ab578df568e78d526dc78b1c90178a92ace78a547bc789d979678849739
  | 6, 25 => 0x82f20f8182e681a382dce69482ccbb3b82b2d6b182abb2fc827d4cd4827c2777826787e28261afec8245ac288243af01822f41f2822e7a7d8227ff8681f6ad4781f0b62881d79e7081d69f5c81bc782981ad616881ab3e8c8187b92381788a91814a25ea8142d4838117467280e9850580e34a2f80c7752980b00a6e80af5cd180abcf99808cfd408072504d8065e1b6805527ed7fb829597fa52bf97f9d03447f95d5887f6aa77a7f5dffb97f4079e87f2da2677f2d989a7f162ddf7f08ad717eed90607ecb07137ec7e21c7eb9dba97eb4797a7ea15fcc7e98c3ef7e528ff97e5187567e5120317e1e5d847ddc3a6c7dc758897dbbf3e27da1c2f37d837b6c
  | 6, 26 => 0x885a92bb8833a9b487930d7b878089a38765ed6c87656ad4873d1d238728a2e6871dd8fc87195e2587104e6186ee49ea86ed849386ed47bb86be98d286b73c6386abf7a286a2dc1786a252fa863d0f8f863bde83860be58985ec199f85cb8e4585be3aa2859e37c8859b27268583bc6b8570b1f8855d6292853907cb851dafd98508766b84fcb60b84e6a0e784d40b6f84c5da1d84c27edc84beaebd84a82d258485e9b584805e328476c323844272328431b14a842ae0e7840e858a83e9909a83df523383d6ba1883c4157783b67d78839f2b3c8375b5c183707beb836dfe32835a943b83511de18347c7568328a24d832851d2831ad7e2831a224382fada94
  | 6, 27 => 0x8e91f7428e878f0f8e8731c38e71c0b28e6b394e8e6481688dfbe62f8dfa57168df8ce198df0f1508df001088dee55938dcd842f8dc880018d9ef4ef8d7ddced8d3d197e8d24caef8d19862e8d14c11b8ce78f538cd1af488cafea5b8caeb1168cabab228ca5e5938c5695ee8c4884548c44f81c8c33df348c305f5e8c0a8f548b90515a8b8ae4e98b7113fb8b7049b58b63b0f38b53ba8a8b4becac8b3bc32f8b2aefdc8aee9a558ae4d6088acfdfff8a7c14168a6184b88a55748a8a2ba6e88a0cb9c889c874a889651a838954102f893bb0b289360db7891a9e1588ffc9fb88f7575888e8fbe588c1c1b288bd0565889a18ab887f5fa9886b82a888625c36
  | 6, 28 => 0x94665ca594580ad7943f9d9794305a06940192f093ebb3b393d5b39593be07ee93824fa793551ddf9337e706932c0ffa93173b5d930355a692ed4ba092e46e7292bc19c492b4184b92a4d7e892967d77929678d7925f3213924d93da923bd706922dcfdc9227074a9223d5e391ee814d91e023d391c980f691c39a9c91b2ef0f91a0bc9e916f271691516de0914b60a391223d3591120c7490d993fe90cfc20d90b151ce909511aa90759de5907475b6902695cb8ffdf9df8ff137948fcf85108fc598fb8fb888058faca99d8fa338c98f95943d8f8ba20a8f8774f18f7dc7218f7ba52a8f7af3608f5b40ab8eecee358ec76cc58eae9daa8ea91e798ea5022f
  | 6, 29 => 0x99800215997d9f7d997cc6bd99728a6a9934b364992a284c9921a6d7990b342998e9d27a98e3564c98d6585198bd08e098bc47b19883af4c9878d25b9847749f9837f69b983554a9982aeafe981c950b9802746597d8addb97c4344e97a18fab978fcbc1975e4c8a9752602697509669974979bd97464e1297454143973fa92c972145d79716b1ad970d5e4a970c960a96e9d2bd96dc18d296bf53e696a2d67c969ae38d968d98729673676b96434ae9963ad40f96391f7596334bec960b80a895d9715195d913e595d4f21195b461b3959e892d9594faa7956a02a795464249953c154d9508a91e94cc472194c5ec8994c2b52494b3aab194b02044948dc5b8
  | 6, 30 => 0x9f18d6f89f1172df9f098a4b9ef42c019ee90b809ee863539ee5d08e9eb86ca49ea012109e9b9bd29e7a7c519e5bc4649e463c679e39b9119e1510ae9e13164a9de1a5ff9dcd98c69db708499d8a5d5b9d7cd1db9d7a49429d5a4f729d02677b9ce1902a9cdfe11f9cd626629cc58c569c91e8c59c8c6f529c588e859c2e52649c2768ba9c2602879c1bdc9e9c0e79f89be3302e9bd872909bc0cb719bb5da719bb3d0d59bafa85c9b5a373b9b45cf589b383dea9b11c62f9ad8fe889ac5089d9abc05fe9ab5ad989aaf928f9aac94529a8a2f959a7b68d69a59b1909a4824e29a3b2e209a2fe30f9a2155249a0787bf99d5469599c05aac99a5b10599999e86
  | 6, 31 => 0xa3cd4050a3cae086a3c7ddfea3c35e71a3b9828ba3ae418da38d48e6a3817cdaa36ad4f6a3650b98a336c93fa2e1b633a2d3bdfaa2ce3168a2c4f621a2b11961a288ad07a25fa3a0a252f922a2514dada24706d4a2464430a240e7eea230b3dda20ef659a2003086a1fa53f6a1c7d944a1c5070fa19bacb5a1997a9fa164fb7fa151fec1a1454acba144b377a13897d8a13215ffa104baa7a0f7b198a0d7fc9ba0d53b08a08e387ca08716f7a0823fe2a07c35afa06bafefa0691387a05eb50ba0524933a0458302a03ce3c9a0386b43a02de9389ff48b659ff071979fd341cf9f9a13039f67e70d9f6789c39f66b86a9f5f58909f5dd5099f5bcd119f50e4d8
  | 6, 32 => 0xa8832d17a87d017ca84eabcda84d99a0a8398aa7a82fb4a8a8246ec5a81f03bba807092ba7e69052a7e004aca7dd0f29a7d874a0a7b89cd3a7b6aa4fa7b2cc2fa7b112ffa7a7eaf9a798fb65a78f0814a75eb3a0a704faeba70465daa6f4b12fa6c1d13ba6baaef1a6b6bb62a677c3b4a671209aa65d3ab6a6442602a643329aa640d05ba63e9811a63a8704a625a067a5ec9609a5b4c229a59d6edda58c12f1a5764ce2a562fc09a55f001aa549aa52a5499a0aa543833ba525fb30a51c5f71a519987aa50886fea500f82ea4f3d914a4e377aba4829f3aa479261ca46ad70ea4680df7a45c43b4a44d0fd9a4380f2ca4156c50a3fb9d97a3f23662a3eb2a3c
  | 6, 33 => 0xae9b7c94ae8c9247ae865694ae7f34a8ae4f56abae08a91fadfe94f5adfc96a0ade2fa2fadd10a05adcc422cada0eeeead97cc95ad88ada9ad86d561ad6508b7ad5794c7ad31ae37acba9654acb0c126acac269dac37a8b8ac3621caab899b86ab81bb89ab810390ab7d7b36ab430b42ab38ec1cab38800dab354d9bab303c00aae4cee4aacb8ff0aac3c736aa9dcc29aa66aabbaa54c38daa226dcaaa0f5366aa09cd9fa9fca216a9e72701a9e39ea7a9e05a4aa9c1193fa9bd83cfa99b710ca990787ba98d5a97a94f44bfa94d20c1a9429e33a93bbff4a933927fa928e4a3a9123d2ba8fc8faca8fad4d3a8e2271ba8cd322ca8c75daea8c42078a8c087ae
  | 6, 34 => 0xb41bdfa3b408efe5b405ee3cb3ebbbb7b3af112fb3837257b36f17c4b36b98bbb34153fdb33f016cb331484eb32780e6b325287ab2ffd647b2e81e35b2da921cb2d2fb0bb2ca43f0b2bebc7eb2b60719b2b497abb2b16c8fb28aa1ccb26ff347b207fa7fb20606aeb2054513b1f45d85b1ed5575b194ffe4b15e9897b157e592b142a9e8b13a7099b12d6053b1182f3bb10b5ab5b0f079f8b0d6726db0d463cfb0cb377ab09f775bb084cadfb0717212b065cbd7b054b58db0360dacb032cb16b01a4ca9b00ac050b008ff98b002d1d9afe8a09eaf96732faf803354af7d33efaf7cd6beaf707731af4e51faaf19960baf139ffaaed8f1e2aebc3a59aea4e0d6
  | 6, 35 => 0xb99bdf84b9968efbb98e8086b982c026b89fb29cb895e84bb8885f16b8752a0bb85ae401b85710c0b85213d6b84becbfb847e630b83e9019b821afb7b8185675b7e6f9c1b7cf2e66b7b3b732b799c159b785d43fb7818fa0b780f8d1b763275fb75a2ad4b756e54db74dab72b72d8d5bb72be0beb7065085b6cf437bb6bd5a58b6bbcb3fb6ae09a1b6a2c90db67e85eab6330e3eb617019cb614199ab60a4000b5f80412b5ebe138b5d773b4b5c05b9db5b5bc32b5b4eaa6b5affb01b57842fcb5504ffdb53e02ccb53566ecb50e62f8b505e8dab502bd7ab4cb24ddb4c96a04b4b10ff1b49b635db48a7366b4830305b4783a4fb477632db456dbe7b44b96ad
  | 6, 36 => 0xbed7d41bbec30c54beb7bba7beb39a94bea0830dbe94372fbe8001c0be24dce1be09b4eabdcd39d9bdbe2cbebd983225bd8b3859bd753545bd629839bd430f80bd3202dcbd22a0cfbd2248e4bd1b982dbd19be05bcec7232bce62531bccada9cbc9688f7bc7024fabc676acabc63564ebc4daddcbc400743bc386a34bc234abebc0693bebbac4738bba2f578bb995e4cbb7fb67bbb466eb3bb460999bb407bb5bb36cd2bbb332932bb11735ebb08f1e9baf801f2badd0adebac393ecbab27dbbbaa62ab4ba91efa4ba8c2afcba896e2fba3e7326ba3a3aacba00bde6b9ff81bdb9e3b15eb9df50e9b9cddc46b9be5a31b9ad079ab99ed6dab99d1c01b99cf09c
  | 6, 37 => 0xc370913bc36bcc95c3416b38c32fa09cc32912cac30d3bdec2f6c052c2e817d0c2d4e5b6c2d46b3ec2c539c5c2be9111c26a5805c251d361c2449abac22e8951c2250e00c203e708c1e81910c1e81418c1ca4f9dc1ba8ce1c1ad4a5ac1a38aa1c1835c6fc17e9032c176736dc150febcc13b0927c135f476c1309463c12d900bc11dcf80c113b940c0dcf829c0baba4dc06f7163c056389cc0519836c03a5f9cc0246c7fc01c7639c01a30f8c01a20b0c0067883c005b32cbfe4b3a3bfbd2504bfa6035cbf9e4633bf9be436bf8eec64bf8267b0bf6c4244bf6167a7bf55ea1abf4ed490bf4e30a6bf49d619bf1b01a9bf1a2271bf1616b4bf0c2df5bf0b9b5a
  | 6, 38 => 0xc91a9387c909662dc9061393c8ed28f2c8bcfecec8a2417fc898fee2c87fd6dac83c42f8c831c481c828dd53c8281b6dc80e0e6cc803a936c7ca89f1c7c08a2bc7b6a933c7a897b3c79e22efc79c0d3bc79b7cfbc76d40f8c761404bc733160dc7214512c71c8981c7101a59c70c771cc6e9ec34c6d98ae9c6cbcbf0c676b1a8c66432ecc6027b62c5fd9e63c5d16abec5cbfa1bc5c818f4c5b6bf5cc5b0aa26c5920f26c5876883c566953cc5375be9c5254a33c507ef6ac4ba6a74c4abb28fc470f9d5c46be923c469f4bcc4577aa2c41e0c58c414b916c40db43fc3f05251c3edf287c3e14ac6c3d1538ec3d0ab1ec3bac07ac3b6d0a5c395a59bc3790dde
  | 6, 39 => 0xce1c5d08ce060c30cdabbfaacd92c592cd795202cd411603cd405072cd39339bcd320089cd02aab6ccfd93d7ccf8e065ccf6f564ccf6b593cce2aacdcccc273cccb6f4c1cc96ee96cc84d29acc74a398cc4d77c2cc16f453cc165888cbf87d36cbf70149cbf4d8bbcbe8b5e1cbb28be9cba4ea75cba31278cb975ab3cb90c89acb7cf76dcb63b748cb504fb4cb3a8770cb3a316acb3968f0cb370373cb323233cb2d2f49cb269c0bcb0bc059cb025c17cafd1207caef5cd6cabf2990ca5afc2cca52abf7ca3a6bceca35f6dfc9f1bfa7c9c7b516c9b67325c9b4fc10c9ad9785c9a0fae6c98f7be4c98c361dc975677cc956dd3ac941f9cac93a6d6dc936b8d6
  | 6, 40 => 0xd36b307fd3551ccdd33acc35d33203edd3229a7cd3205c66d2f50bbfd2f4a3efd2ecc87ed2d7a9acd2a2a0b3d27d11ded25e5f80d21beeabd1fbc0a3d1f29f8cd1c0648bd1a815fcd1644a54d15d829ad159016ad13a1c2ad125a026d11a8567d0e64c2bd0e4eef8d0d6849bd0c88ab8d0c138a7d0a7fa5ad09b624ed088ffa5d06e8865d05e7cabd058c2fdd04335e9d029e6edd02401b1d0234ea9d00e8972cff394c2cfeca189cfe3d48acfdb01bccfd34420cfcbf3eecfc4bc01cfaaf9becfa901b3cfa6f5fecf9fe8bfcf6c4c43cf685692cf3ca80ccf287b6dcf07779bceef2316ceed20aace9f394dce900a5ece8acc57ce535139ce4bbfb5ce1e91c9
  | 6, 41 => 0xd84a0d9fd844c1b8d829a178d7fce579d7ebffdad7d9ff22d7d1a5a4d7d09b3dd7c71267d7b3ebc7d792aaead7907801d76592c4d746bd21d7413145d7376358d72f0715d712b732d71220f7d70d1046d6e1ad6fd6bceb5cd6ba86dbd6950074d691816bd671f4bfd671cc5ad66d75e7d64ccc03d632a430d62d35d8d6214128d5e955bed5d7a2ced5ccf633d5b9f9add5aa3698d5908825d57dd89ad55eb02dd55df707d54e1276d540e3aad52cf365d52b644cd50d4c32d509029ed4fa7943d4f85ae3d4f07d9cd4aed336d496048bd4876499d4811c31d4739abcd4698a68d448e408d41dce71d3e33b88d3c9f0f8d3c7c128d3b08606d37658d0d3703942
  | 6, 42 => 0xdd93eb79dd9154b5dd85aa3add852185dd571c69dd545ca8dd53e30ddd3f92bedd2d21e5dd05e924dcfc1d68dce77dd3dce56ee9dcd8aac7dcc3a4f2dcb89fb6dca345d9dc943f54dc8379efdc70ac19dc707dbadc4a2e23dc121738dc05e077dbf9b80edbea9b31dbd74a58dbb17c38db9752eedb7cf637db79a6e5db71ee7edb59df2cdb13ea21db04c413daf34872da8dabaada89d9f0da57ea18da37acc0da368b8cda246ceeda21d43ad9ed26fad9ebe09ed9e50a35d9dcb49bd9ce2837d9c98d56d9bed818d9aee793d9a8e6b1d998bfc3d97caf91d96ae784d9652b0ad92a3558d908a030d8e8c029d8d3f1efd8bf5fd6d8771ae1d86efec0d8534a6b
  | 6, 43 => 0xe269044ae22e214ae21a3f52e20eb7c4e1f551dfe1e622f0e1e46545e1e22b3fe1cf0aebe1c530a3e1a66e70e1a48a4fe18e80b7e16d7a84e15a3677e122397de0ffe9f1e0f83345e0f4447de0c63a42e0ad8ad2e07493c2e05b7550e059f5b9e0371be2e03284a2e024dcffe0120207dff71dbcdfeda4b3dfd87610dfb1fe65dfb1d0b9df7ade99df6f2322df66f12adf56bc58df4c7131df3178fbdeef0f63deed3e1fdee5b07bdec8b4a6dec0d8f7debe792ddeb59d76dea1da34de95aa1ade812ec8de7b2aa2de772eb3de666465de61d8ebde60ab7fde37874dde17f42ade1429ddde032e78ddfa0f2dddda8a2cddcfd816ddb751e9ddad7359dda4f1e4
  | 6, 44 => 0xe818c354e804c7e7e7fcf376e7f28853e7e8ce30e7d475a8e7b3ae7be75a5743e73a01ade72fe04ce70cfe35e705256be6f376d0e6de4c6ee6d18551e6a1530fe6924166e67ee6c5e66e899ae65eb8bde64b2451e63f3c10e63235d6e61b09ffe619d1ece5dc46ffe5d3b07be5ca819be5c7426ee5c07ab4e59dc49ce5975b12e5881ea4e56b48dce567d70be5514195e54d7817e5397cb5e51e9213e5192f25e50745d4e4ff80bce4d5abeee4c8ce0fe4c3a4fae48cdc77e464cb04e4568cdce42122b1e402c21ee3d93edde3a89453e39fa026e35f0d32e34c5f5ce32781ffe3024b27e2f73a5de2edd61be2d45d72e29afcc5e27fa5c4e2730130e26c3903
  | 6, 45 => 0xec0bcdb4ebf44105ebf3701bebe9c80aebd4ade8eba9b53beba70b41eba23326eba0096eeb8f9746eb87d4f4eb60e8c7eb3ec5c5eb3db853eb1943d4eb0c8c1eeb06b406eaf8dcd0eaf46ba7eadbca4aeac41b68eaad2e7dea9749d7ea902df2ea8616c0ea75bdf8ea706f65ea380d36ea17c497ea16f491ea0d902cea0d2eb2e9eefb46e9edf865e9e36613e9df7989e9ca96f4e9b70af5e9b5a24ce9b3e61fe9a9ca77e9a3dbc4e99cf978e98ff635e984433be9742496e971f524e96583b3e9371a0ce8fd6d48e8d47e55e8d3de3ce8c12fa2e8bb3633e8af1290e8ab22afe88eeaf7e8830bf7e87c4650e868abd4e86364c4e851f3d1e84d6b0ee832bf2f
  | 6, 46 => 0xf081ba8ef05d80aff03d7a9df0336035f0226133f015dc6bf009246eefdd3853efd3123fefcc13b4efcacb4eefbb1891efa98263ef737d49ef6afbd4ef6314f9ef4cd18bef35eac6ef1032abeed30ec9eec0bc35eebc347fee9983a6ee908421ee73ef8aee573519ee54b3c8ee44644cee3af611ee22fab7ee154bdbede8d483edca657aedb6f9f3edb53f1aedb0c070eda83052eda2a1ffed7a9ed4ed5b2f4ced4391caed3c0fb5ed3a36cced376bc3ed2257f0ecfb3426ecec7551ecdbb08decda12fbecd1f6daeccc4749ecca0d25ecb15418eca827a5eca7b9d2ec92cc0aec73071aec6a236fec4327faec36173cec2e0940ec2a0a81ec21b6e0ec1085fe
  | 6, 47 => 0xf519f3c2f5166acff511dca1f5071232f4aa769af4921b8bf489cb64f489cb05f45d8028f414f67ff414322bf410308bf40871cbf4073968f3f1f627f3caac54f3be35adf3bc1a1cf384a771f3827ee3f3801733f36b039df368703bf3536250f33f8566f33cc8b4f315485ef2efeed5f2d09d8cf2c5b2b4f2bc8680f2b40e1df2b3611ff2a01a82f233b083f230784ef222fb50f21f72fef2170da8f20fcc9df20fc1b2f1fb8f7cf1e8a254f1e41c7ff1d7572cf1aaf07df1a19cfaf17cc543f16a426ff1666b5cf165f043f13b3dadf13a74a9f137e23bf133bb46f12278bdf10dbaf2f1063df3f0fbc433f0ec4c0cf0cf448df0cbe5cbf0c45efef099be39
  | 6, 48 => 0xf9f0ab88f9ec8f44f9d2e8e6f9c8cd3ff999d7b9f99168d0f9818a2df95d7d61f9493405f93d6d4cf9386295f9325f91f8e4b083f8cc9c37f881c38ef87c4b86f8600dc6f8584b56f85630e0f8055e75f7f262d1f7dfc1eff7d0dc11f7d0a10cf7c77553f7c2054cf7bcdf4af7af5776f797be25f77b6c51f76bd6d6f76b6942f7687644f75c08a4f73d0b7af7395226f717e83af7071100f6f65b19f6dc3d9df6cb0f3bf6b5507af6aa5f7bf6a92613f67ac6d2f6795090f66fec4ef65e095df6445329f639a240f62a65d2f62828bdf61c96ccf609668af6056820f5ffa3e1f5e8ac2cf5ce48e6f5b68557f5aed30ef5ae0ebaf5a0ea9bf58640ecf51bd128
  | 6, 49 => 0xfee4bdbefedf6b98fed8b612fea975f1fe9800cafe87c34afe7f12c2fe66fc6bfe65df6dfe25f610fde5a2d9fdd414e0fdcf2c26fdc7c103fd9f3052fd90d7d0fd3fd761fd1e2e4dfd1cd781fd09d2defd0880eafce8d9b7fce8c94cfcda5bcdfcd8813bfcc384a7fc9dd9befc95b749fc82416ffc80b256fc76f516fc2b0dabfc0dad32fc0443defbfa5c59fbe7c49afbc9e543fbab1b50fb9b8740fb7e1178fb7a9b43fb6ff64ffb6a01fafb5d4ea8fb40a565fb3f164cfb1b66bcfb180526fae231f1fad44601faa90301fa9d9133fa901a3ffa8e48fbfa82850bfa81c0b7fa6a6548fa5abec1fa4e230ffa35fe19fa3008b4fa2f0ec9f9fc6be8f9fa532c
  | 6, 50 => 0xffff9b07ffe3fa89ffdef60bffbd0d8effbba740ffb6ba41ffa89875ff923523ff8ee1d6ff8ccadeff6678f6ff52034aff401c19ff2d688cff0e6f6bfef91c0dfef4b794
  | 7, 0 => 0x19ef57cd19b88af7199f39401986eab11949af15184e1a8e17d2697717aab85b1701e54116eb4bab167b5bfa162a946a1600da76151f252714e17f6b1495c97613c78a9613622b7013195c2512d00b3f129dfe451288ee2a119c9bfc116b79041120ce7f1070a54c1058cbbe0fec26080f7cf7a40e8cab400e7383530d5df6510d59fc0a0d4569f10c74e5bb0c6da9dc0c4d1c820bccc73c0b9f98b20b7c984c0afc43060ae593d50ab33ff30aa4161f0a26f5fd0a03e2b509e2bbbd090f691808f6698f08211c8608088c3707c232ef078efde60728aace06757699055409fa045f366803732ac503254368019d2ee6007e8751002ac174001d64ce00030188
  | 7, 1 => 0x327a6bcf3216e1eb3161aefe315e8b562fe39c9c2f96325f2ec78b8f2eb518e42e71161b2dcf3e202d4ee8da2d3da6d82cde55712ca7a2c42c56ab272c5545952c3561912b00d0ed2a4d93002a49f71c29d57b052982f0a92941749e292bcfa329014be2281e720c2815f0972780884f271da32826a5cf57269d4de22649ec73264668cd2583c69924daf21d249ff5e02429127223423e9a22f48f8c22474c8e221681752200a8ef21c99be521a8620b20bc0fdd20b0149c204dd375202fbf56200041441f7d4f3f1f436d281f16380d1ea802361e561c021e50a10f1e2ba0b81e29e5df1dfa2eb11c27b8bd1b8aa26a1b4f0df71b25f3a91b0173181a79258e
  | 7, 2 => 0x545eb2a0532816c4522a38b651db392850ce08e55081c56d4f3843994dc3a3e64da683cf4cee56dd4c6898454c67d2ee4bb75dea4acb0bbc49a52f4248d4e29647f675d247e1d63d47bdfd5c476b04834696b5484543d86944e04f8d43e767d243e3189343ccde544318489243111aac42b0cbf64298ab7f4239937641cff51341690f4040b192b84093c2373fdbc0b63fd137863fae35903f63e2d23f4a3df73e4f75373c148c763b26db903b1e5a1b3845e13f37f60e72377f2b0436892dda364aa81e36233901361f6a7a361a5168357eca0434b0cb8f34a05d4034868e873467e4ca3414ebf1341309da33d80d6533c4796133445ff732d3405c32a2f01d
  | 7, 3 => 0x6e1e5c2d6da1c3b66d5a53076c44dd8a6c371f126c0ce20a6bf2120f6be726d86b17bd386ae1d4516add4a646ad94e756ac3f8ad69f37477696d303769676b8f69478eab673bdbb865d9036665894a34656abff2655ea32164ecb13864d14571648bc13a6432baff6410a77f63f4caac63bbb51462f72036625700df620c88e1620ace08618cfab1612065036029e0ea5f247df25e5072d55d129b915d0a1a1c5cc09c6d5c56672d5c2e13b05c2e03685b6e43635b4f406c5ab570fb5aa47af9592eb58e58debd545876b19f5836681f57f58c9057b612d957aad7145767f31d57661a9f57647bd9569c8b905660260a55eec41155b03962556b85ef548f0387
  | 7, 4 => 0x8fd54a878f9570a78efce0908ee8f8598cf1d9728ce78f538c9e72d38c58e9438c461a4b8c115cc3896aa0ac894af979889a1c76886ab2df87cc21bc87c4cf6d8734170386b042d186981ddb863508a885d40fba85b08dd785947f53840e858a839f2b3c82dce69481f029b780c5dacf808c3863807787028072504d802ccc167f5dffb97f482aa17f2d989a7f162ddf7e71ad8b7e190e847dcc62317d2e058d7cfbddfb7ce14cc37bec58c87b72526d7ab5bcec7aa2b5877aa1ce377a04c1c179cc812e799176c17891b3b8776eabe0770f4e3f764585d575ff193a75ad197170b86cf8704feb476f89a1c16f841bfa6f54f8096f367d346e312aad6e245b70
  | 7, 5 => 0xa9850e5aa8c42078a8a88f5da88cdbbea84eabcda7f9f41fa7d24483a6f26c63a6a2b5e6a5a6b4aca45b0436a443a8c7a43b2752a2fff895a2ce3168a252f922a22f745fa18c6593a15a2756a15198b3a1454acba1451a55a05fc2c49fcc52739f9ebb499f6775559f5f58909ee7200f9eb86ca49eb2691b9e973ce39dcd98c69d4bf3ff9cf4740b9ce146989bd674b99b6916489b291c169a7d73b99a610ae799dba3bb992ad461992a6f0b989ce8d79863010697d8addb97ab739f965d278f964b5a889642d913959813a09546424994f8933b94c2c69793cd9f9493b7475f9398e02493788b2f9241ef53922a2e5091c7c61d916f271690b3b74b8fe463b1
  | 7, 6 => 0xc33ee7e2c2f4f898c276e94ec228986bc174aab4c0a4267ec0662372bffc0f12bfe4b3a3bfced975bf431b9abec2c28cbeb7bba7bdd900b0bdd07f3bbd32e713bd299b96bce62531bc666fa9bc20aa84bb285d15baa807cfba8c2afcb9bba6c6b98e8086b982c026b8fccd3eb8e659bdb8a22e58b7e418d8b799c159b762f0afb6ae09a1b6769e81b64ae254b6166fd6b58372c9b53566ecb3682c48b366aacdb33def40b331484eb32f8d75b2b1ba1eb2250ec3b1ed5575b1734439b1419ff1af69b01eaf59c7e4aef8a561ade2fa2fad5db9eeace40d3fac6dc52babe51739ab95585aaaecc24aaacb8ff0aa9dcc29aa213212a9df3dc2a9d1b302a99b710c
  | 7, 7 => 0xe269044ae251e373e20eb7c4e1ae80efe17cb21ce0ea08dedf155b97dde07f51dc6c9a6ddc66beb4dc4db2cfdc45315adc0e4c9adbb99604db77fd26db0dc7e6d9c98d56d97bde48d951a140d946d8ecd8f0e129d869ccccd850eaa1d7717f5dd759c815d6f12a17d64b112ad5d7a2ced5653317d55cb1a2d553ec49d4eb50a0d4201d1ed3b632b0d36f260fd1814d14d0b127e4d088ffa5d008aa5fcfb7b15bcf291408ceef2316ce8d4acece02d0e8cd3587facd2be1a2cc603af1cba2ea2cca5afc2cca575ac7c9b67325c75b9e0ac70ba5d0c6bcc35fc6adaa0ac67374c4c5375be9c522e6d0c4fad20fc4ba6a74c4821a33c459b9f3c41b66cbc3e14ac6
  | 7, 8 => 0xfe156072fdf2ee4ffde5dfd5fd6f68affc4bc64afb5f741cfb43d8d8fb3be1aefb03fd2ffa9d9133fa8b0680f97e1a4bf93a33a8f8f703f0f8267fbaf80397ccf7914169f609668af5d9919cf57fc3a3f51082ecf414f67ff3dbecc8f3d9f264f33668d9f2c3a399f1e8a254f16c2f4cf12017d5f114d409f10913a9f0f111e0f01d1233eefb8f7eeee94432eeac7819ee9983a6ee994bf8ee22fab7ed2257f0ecd1f6daecace8f6eca7b9d2ec16e3e1eba9b53beba23326eb723650eb6ff03de9a3dbc4e8df144be884c7c5e67ee6c5e64e4f98e631ca24e5fc240ae5c07ab4e4fb2e48e4b9276fe489b698e4063d6fe3f418aee3828b93e2f6cc52e2b34df8
  | 7, 9 => 0xffae031b
  | 8, 0 => 0xb762f0af8fd54a8734b0cb8f21a8620b202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14200000184000405100b14c4201628804029110080400000023000e20100000000000084010207100b000a2016000c4029010481800000028280e2014608240000008411020310080000003608804024110080400608828000000100082200060288058820100800000060008020900314804000000380000002
  | 1 => 0x18a2024130480c0005083000411066480c402c110480c0001082b14062014280c4020031441400050828000610500108201080148190a20100c008520160908406c42048118205100c10c12030301c4028110080582601008000a10468880402020388040003082304022010010220a40038804800510090006201
  | 2 => 0x620144020001840da0011008000610600180202d00188040062080b24402012080c402003044059201100b10022010000420c410088040005080808062010880c402c503880400608818000a103090804020010040400028800000e10148980402c101880c0007082800841038218240200304418006488294002201
  | 3 => 0x6481c4021230480c00028833040a2034881c402c40388040024080420412066200c40200104405a203100800811016080c4029101880420071008008410620814402d12108190201100800481034281c402002044118a05100800061010019220200008404000688284006201628044028500880582071009040e201
  | 4 => 0x108202003204040040080a000620108014402c80088050803100a40062010018a2068102880400240832140a2016400c402500388050820100a04802010001c2069000880400010818000e1064290840200314418a005100b20402016499040284008804002088180085101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x121108070000100f0e030d0c00000b0a03090309080706000005040302000100
  | 4, 1 => 0x1a00001e000e00001d1c1b000e1a00191800170016000e100f15010008031413
  | 4, 2 => 0xe00120000000f0f000000221107211208050020000b0b1f0f0e190500031701
  | 4, 3 => 0x11a0000000819260011030517250103031a0016051f072217030324191f23
  | 4, 4 => 0x32b25001e012a000909252200290813080000052811000308272127000107
  | 4, 5 => 0x100000011172d030016191700102c280a110000170000002503000703030700
  | 4, 6 => 0x2002505290031033000000020251a2f2e25000e12001e00030f010e280000
  | 4, 7 => 0x428331a1100320328211f191100190019250022002a031e10
  | 5, 0 => 0x1d2303003a3917381737032336261104350131001d02170c001a170a0e263400
  | 5, 1 => 0x220003e250029341a06221a2b0a291e030834403f03003e3d05073c003b2025
  | 5, 2 => 0x230a1a2611401e1d1a0b0a331a4309000125003e00001a043942051607000441
  | 5, 3 => 0x11731192a48344703030446420016451744201e2811340e211d03080008280a
  | 5, 4 => 0x1a044d3d00334c304b211105030c4a1a000622070009493502231a0006054700
  | 5, 5 => 0x16201d40210208444f1f23222b051129074d1d17004e1d0300080e4b1f1219
  | 5, 6 => 0x4c01471954063909005306424731190b002235043d10524351232b0800500822
  | 5, 7 => 0x19084f1a08112d4f3b040335220703173826081a361d05090111000620532b11
  | 5, 8 => 0x42302b0519015619425500210901030e04021912344f25101c221616350a1c19
  | 5, 9 => 0x57004716071c4c47103539012b1f22400317300716260e01052b1f0040250725
  | 5, 10 => 0x2302083119251f2b0034121a4f19080936021e3e003c1e400e00040048360f06
  | 5, 11 => 0x31254f030836003400201a5011432625230308590007431e1058260045260350
  | 5, 12 => 0x4f391c211a5b1940001f5a0e113c0105041100290719000600111508081711
  | 5, 13 => 0x1128115f35055e230000042525341a000033032d5d0700030a351750431a115c
  | 5, 14 => 0x5b00231f261c250e1711210e331a191700003407341000005c075b3d39033c00
  | 5, 15 => 0x4004006319620e25000851196100310a05340813603135213c4f170828451004
  | 5, 16 => 0x27235e092511003d6433071d224526044b19251100014f3c08095511044b571a
  | 5, 17 => 0x351f070a1100251f014a194503191e21292317130c3d3321404c2665083c1157
  | 5, 18 => 0x22170009663110250019213c4f340000081109005033391c5921032b0111
  | 5, 19 => 0x5b23000845403a01340030393d00002e050d003404200817251f25233117011d
  | 5, 20 => 0x19000011002121222b396841032b4a0c0a21672b25084a004f001e1a064b1f5e
  | 5, 21 => 0x9030926202b4c01010325091d032f08690407113326034f48040c1e16081700
  | 5, 22 => 0x392917104f3a3d3550173d17554b4c2a2a003d124744256347082209036a2808
  | 5, 23 => 0x1609301a26211d4a1f2811110103112b092521090725012111002b001c194c30
  | 5, 24 => 0x520c2034190c23015e50114f0839221e00281128030020170700001f6b314035
  | 5, 25 => 0x351d19252229080300250240004f2b192307190339232b2e2307341905500910
  | 5, 26 => 0x30000058010803006c20090040352503194b1f1a01113617090003094f310726
  | 5, 27 => 0x11091e411134081908371d404f3c5b504f1f0a221a1a502b1e0e00283640040e
  | 5, 28 => 0x230900281134110035280b1f410e3509331a33190a45213d4005261f116d081a
  | 5, 29 => 0x5f4f402024221a50311f000e2d00112336004b0622202945093c3309666e1100
  | 5, 30 => 0x112008004f41114e090d7010226f1a113d3300685c21403d0c000019171f23
  | 5, 31 => 0x3100194f3070261102004a4b4c1703004430520f471f1a113d095009070e2340
  | 5, 32 => 0x30300016291b31214b1717093c1a002247260035083d710329116b0820504003
  | 5, 33 => 0x124522390929111c25395036070900110e4f02720e2534225807172b00042420
  | 5, 34 => 0x2244262b4f0026432e4b504520714030030e08504406003d476d11081f372110
  | 5, 35 => 0x2660d2973250939110c074a501f004b11094c20301530102547091607172909
  | 5, 36 => 0x111a4a36010025234436205d3427023041331c092808456807113e2109261a
  | 5, 37 => 0xa344b10190930252630682302346e2b00343d2969364c054f26080033090d25
  | 5, 38 => 0x22312b0826011f0108284f28211123263920392519112360221903034b093002
  | 5, 39 => 0x230044051128173d72011700584f60093019210e25331b25173e093c260e2939
  | 5, 40 => 0x6206453511001911260822680301610875740007110a024a044700560a4f0828
  | 5, 41 => 0x901391a0e20280a6811091a001905734f1a2a1e445d0276471909251f330047
  | 5, 42 => 0x1d000c0219021a291a4521231022053428194b02114d15390034032577173401
  | 5, 43 => 0x2908002139291a3c33003340175e01412919010317441e0034000a190c1a6810
  | 5, 44 => 0x21a33091a0041124000050a6d110a0978176808224303330e364c501a353b21
  | 5, 45 => 0x3940254f2330193d1003253c1008043e66090c2210301c4d2b0a080156772522
  | 5, 46 => 0x223642090a53110e533c50251a1d7a1102054c2b29066f200b29001a7279081c
  | 5, 47 => 0x6202001a00004f4b4000061d1c0043470c004d4f17114c1070017619221f034b
  | 5, 48 => 0x91909194d0c2203684328082021045002110a68230e1712170e2023290a29
  | 5, 49 => 0xe0600431d193c1a063c001f40431102080450260911501a22190c090826114b
  | 5, 50 => 0x1942684050300c2a0e1c0a08064511080334080a231c1a4c1a117a2400470309
  | 5, 51 => 0x440263401003900250a004025304b6d207b5001033339000e081408094b0320
  | 5, 52 => 0xb0a090650400130470308167011434f4503251f3c1d0e0c091929006f220322
  | 5, 53 => 0x7c08030d351f4b1c254309454b0308265a7000500108115e1c1f3c2206260008
  | 5, 54 => 0x1a0804211c0400041a7d0208010a35530f032203261108010e01361000430e79
  | 5, 55 => 0x83406082309062322341b0734391c212517100840343c30070020341e080911
  | 5, 56 => 0x7350322001a482713781019420003100928424c0608226b2635340654222826
  | 5, 57 => 0x1c096a212b0919220820204b2b3968402b1a364f084f173d1b01770466010003
  | 5, 58 => 0xe0502013b7e711d470f2504091516071c02450e1c55000e3133261a47117908
  | 5, 59 => 0x714f1f44000e1a021509541c220c1a106808401a1a222b051134062809741f17
  | 5, 60 => 0x21012b1f024a1004014543280c3c1d010a3300252028081f1122011f354c1a21
  | 5, 61 => 0xc004f042941021e20003c2b003404270019001008223d34280e4007211a3039
  | 5, 62 => 0x1d70251d091c1a080007080353170019024f08352b1a2825204f192a302b031d
  | 5, 63 => 0x53611d3d4520050111191133177f0922174700014839401b00353c1a160f3d3c
  | 5, 64 => 0x452905301d4f19094f25191e00
  | 6, 0 => 0x2304480442081708045933173c0c4c172517481f1936000980671908041135
  | 6, 1 => 0x3f01392504194a670001804f1a45091722032b0411044f196617114081663035
  | 6, 2 => 0x41116283617041101175b76003f00004a3904741936110859114223513f1903
  | 6, 3 => 0x11670c19193444190808660e113519045b0967014c11110c1711334811083f0c
  | 6, 4 => 0x198219111166674d10566711090808095c5b0025486719111135011759081780
  | 6, 5 => 0x48311812839112817014419506800193f1f35480c175633080819081119036a
  | 6, 6 => 0x17174a6774801e110834766601114a08114c11115b1701685c2519114a4a1180
  | 6, 7 => 0xe5304390c1a680c21351e1d4a51115e5120741711506619114801251900684a
  | 6, 8 => 0x45219011739115b28043c48030e0c5e11081183011145202148193d1766074e
  | 6, 9 => 0x8178500844f173d3f044a3610233c11567419741111041768233f251119660e
  | 6, 10 => 0x84c0c746748417066113f4a48445b6617861919080c3f1159194c4519040980
  | 6, 11 => 0x583436081e410819743d0e04114a68041f66110101201111080333110c280e08
  | 6, 12 => 0x83711090e1140483c1104230401011c1d11080c090c0068011e481111113c11
  | 6, 13 => 0x3970441966114a174a0017044a45044a7408114a171e44351919483f3d081928
  | 6, 14 => 0x1110800004a4a11044a4a4a04480e11482311161f6617111923111768086609
  | 6, 15 => 0x13d35193306714a20341974685c66481f0c4817705e5b06871f0c4a11111722
  | 6, 16 => 0x8744c086625484a5e113f096619041719114a392611094a3911040c0e3d2628
  | 6, 17 => 0x11488833660e114a59330c510c1666564874394c116666805e04486611011148
  | 6, 18 => 0x174a663f51076806191f70174d11090c5611472108040811044a661717040d01
  | 6, 19 => 0x1701111111032933020917014a681f086630800c3517041101014717113d5e04
  | 6, 20 => 0x4113d194a28044a390817112b80664a80096866111948110c11111911791e45
  | 6, 21 => 0x80111510c113c3c114a1a0c0119161f01117019113966564a160e5c19111111
  | 6, 22 => 0x5a2866174a01510e031f0e4a0717111166600c68116600514c45170880041b34
  | 6, 23 => 0x68700c4d51666821231f01068a3d1151344a4a1123671117681111898811664c
  | 6, 24 => 0x44032801174a11014f175023045180114a3968174a4c2608421151190419594c
  | 6, 25 => 0x68590980741122078b4a59115607194a1101250811664f17361156040e0c1766
  | 6, 26 => 0x661973684a48178c0c561174250001685948804a748600191141595e56084a66
  | 6, 27 => 0x1911045b113511685b1917046817685b23561766198111356811021723114a56
  | 6, 28 => 0x4a11111166687004660c004a8074116819683d68664a4f275b11191e45516848
  | 6, 29 => 0x45114a1956663435510c691904234d5625290800804a56115e010c0e1a59044a
  | 6, 30 => 0x684b11112511080874001f17084a8b6866170c014868044a1768683439746811
  | 6, 31 => 0x80e6708681f76351168114a661f884a0c4a1123684866111966481174451900
  | 6, 32 => 0x68510874190c35510804098d760868040c764a683f1119080148196619703d0c
  | 6, 33 => 0x56190a4a67484559805e1768562534511101564a0c51720808485948114f6819
  | 6, 34 => 0x1c11754a2544741119110c19112001040c08114d4a0c115c7468081e09000333
  | 6, 35 => 0x481144114a625b11044a110c01452b170e483d340c34350c0108116851086666
  | 6, 36 => 0x76194a51480a68116819680c3411485b480428565c7648475611090428110374
  | 6, 37 => 0x5c514a0c68762911684c3c6800002303746811190c6821112856173959511168
  | 6, 38 => 0x6811193f171e110c2b1d1e0c481148080817177400680c7400194b683556116c
  | 6, 39 => 0x336751684c5c87171900332511683f6a66336819191a0153661d538987450403
  | 6, 40 => 0x28235076190c0c115e0c480e0303081f670809110176538b21194a2308670404
  | 6, 41 => 0x1711198034286d4a113d48680833764a170868835e173c4833190c0e08801748
  | 6, 42 => 0x110867084f5677286706804811115b17114a480480342666081f0c1111680a07
  | 6, 43 => 0x3c19663c81191968235e8e194a404c08118c3f6a1e360370040448660c441908
  | 6, 44 => 0x17113422281941685951346f11044845351904031140251f2230536817423411
  | 6, 45 => 0x11000c4a441e4a4204486601741176194b684c4a110e113c097667800c4a0168
  | 6, 46 => 0x486644190c0808423f17660800291d5c000470664f0117171753031f25190434
  | 6, 47 => 0x8c3f4a0130195e0c7608330c6701510811116608680c760c174a081168005e28
  | 6, 48 => 0x110048041f117611040c391f030e801111531911483c080e1719347651040409
  | 6, 49 => 0x661948350901030c5b034a250e11081a04174a6a4a6611041111401151016b19
  | 6, 50 => 0x68405109301711191766115b030c084576083c5917687034086619421a4a2466
  | 6, 51 => 0x1976515b39171720340468504c4f1019682200004511081148511f4166190810
  | 6, 52 => 0x510c4a190c3c665b0c765174111f1151041903660448004a20110004190e1759
  | 6, 53 => 0x111e3917086611450868442b25090411117451131117016674040c0811193c11
  | 6, 54 => 0x33365166011f4809173308172308681142660476111115083f17171e04661174
  | 6, 55 => 0x686617110874190344116651110111036623237611114c17170c040c04670c74
  | 6, 56 => 0xc0845444c4a661a175104340c281f0411081e011e194402084a356641765b11
  | 6, 57 => 0x30417080c6600117623113f16045e11251101081728083911344826115c1925
  | 6, 58 => 0x81711660025518b01174a3d193517740c0c065e664a39661745113f3d48194a
  | 6, 59 => 0x17191148171166441176284a6600261951234851674811172519083411341151
  | 6, 60 => 0x4a56193f563511116604194d350c4f0808178f5970342817663311040c0c083f
  | 6, 61 => 0x168613f4748076870111f09484c2817311176093d563f6a190c671701174804
  | 6, 62 => 0x194a0c1174083c19010808485c0519346866024a19113b661d4a56280c041176
  | 6, 63 => 0x4c213f331716115451174d195108514017486651114244671e0c681135118017
  | 6, 64 => 0x6604111108663d00453d4c684a2168454f04111a51286851080717331a110951
  | 6, 65 => 0x4d8966048c0411288051683f0739086611080c04194a6704047043684511003f
  | 6, 66 => 0x440c01114a00171f203c4800175e238b114419170008663f03535308480c5966
  | 6, 67 => 0x332808114508193f884f194a3d1704894a111e3f17192a11094800094d112848
  | 6, 68 => 0xc90014a0c4804041f3c683f19480c1f23112859363f51000751111703116648
  | 6, 69 => 0x4330c5611111e191e91041941451e0867661101178919568019803d1106340c
  | 6, 70 => 0x4804681774333d684a0e01484a395b004a481645683c3c174a25005b171181
  | 6, 71 => 0x3851080c4a0948172311682148703519024a3d114a685e680c11084a0e484809
  | 6, 72 => 0x4044881114a19170733114a251717683f1751481111000c3404684411424217
  | 6, 73 => 0x196811190034813d671711110c03061e0c4a1a4819110c68197601740c3f1948
  | 6, 74 => 0x253f07681c1911001904684a260e110811760c924c4a1104074a010c0401174c
  | 6, 75 => 0x1104170448170180484a94930c6864190b4a091c4c4a484f88110c80484c0348
  | 6, 76 => 0x17041744175e17171e004a0400565119511e0c0a191748254a11592b4556080a
  | 6, 77 => 0x481e1901110411190808114a083402041148034a1134084a0048310c17116847
  | 6, 78 => 0x3504481111201f0c1100661104111168195e4a0c084819594a4a4548084a1648
  | 6, 79 => 0x355904110c0c3317044a00110811170333074519340839514b684a17171a8848
  | 6, 80 => 0x411008708481c4a4a193f1168507611190459833c5642450c1d510811504a25
  | 6, 81 => 0x1145111168671117665b17113d0400004a236a080c480c1100835668660e0c51
  | 6, 82 => 0x360c8c0856482d4f1711170903080717231c030c0c1f5945110419489695484a
  | 6, 83 => 0x1709660468161f5051171e592551481128041f081704115c420a225b701e5119
  | 6, 84 => 0x5b6856000804664404344a25114c17594a0404178793560c0c558b5151194a34
  | 6, 85 => 0x5366680c70795700115b224535342623190466481953255b3c354c4003113019
  | 6, 86 => 0x192916743386040c110048254a5c590c0e5c5e0466041935660911227408114a
  | 6, 87 => 0x40c6804510825165c5904510828170817660404176651194a19087604175608
  | 6, 88 => 0x5b00081f175619510c70174a350c534a1f0408071159511e0876115011253908
  | 6, 89 => 0x3c051781095b3c080c8b5900250419083304041111701706046617116a080067
  | 6, 90 => 0x8001e6810005e08113566191135111117485b19684804115319171f08250e59
  | 6, 91 => 0x81a59085351568b0948005d0c07085c0a1145164a1d480c1780594a01489756
  | 6, 92 => 0x113d3d075b0e513c51284d4c5145420c0c4a00000c5b11043401014a08510368
  | 6, 93 => 0x3504233c113525662367802b17174804190e66114a51040819080c44085b1168
  | 6, 94 => 0x11195968114c39082851680e19191104666a675917172b04170c194a165c4866
  | 6, 95 => 0x19112542801748173c08680e4c114a66190c4b681919110c4a3f234870046863
  | 6, 96 => 0x89005c010c171717170c11011d67331180675b59481134765339510868081745
  | 6, 97 => 0xc11661f17480c4851342b66660e080176886804331187173659045136764c33
  | 6, 98 => 0x94425040708041704596601094a19803d41005b0c11086834035e0e17351967
  | 6, 99 => 0x1998800848351134011711110c76015151484a59092611110c19075919034217
  | 6, 100 => 0x66668b3d6711255b511909352508044800
  | 7, 0 => 0x8080811080880080811081180080819171776013f040c0c1166080c08510411
  | 7, 1 => 0x17040819113f0866089a08081117080c0800111711171111081119081999080c
  | 7, 2 => 0x17084811110808040c0808085b08080811085b08801148041111116708177608
  | 7, 3 => 0x408000c0876081117080811040804190866080c170c17041774080408740804
  | 7, 4 => 0xc190c3f17511104111174081917110c080c01994a084a11660817115b171708
  | 7, 5 => 0x56590c080c0c0c170c174819085b044a4a1166089a1719110c11679901111908
  | 7, 6 => 0x40c170817040c191119684a5151680c9b680419119b041768110c0c1117170c
  | 7, 7 => 0x411080c9b0c08680404040c080817190c511148080111190808481719041104
  | 7, 8 => 0x11080c08110808040804560859010819801148045117081711040c4a1768049a
  | 7, 9 => 0x808115b0c111119081119080c11080c010c0c08110c08110451661711661908
  | 7, 10 => 0x17081104681117047608040876040c1174081966661766191917170c11080817
  | 7, 11 => 0xc043f116619080404080811190808110804800c110c991911190c9968111111
  | 7, 12 => 0x485b1104194899191104040c1111171704080417677619670819170c3f040417
  | 7, 13 => 0x1110c01190c6708110c1704117408193f0c17080808190c080c080c04110c08
  | 7, 14 => 0x84817519b195180080c5617174817196811489b6819084a040c4a1908081911
  | 7, 15 => 0x40c0417040c170c08000c19190411114a4a1117089a4a19089a110c0c190c04
  | 7, 16 => 0x66199b04046804514a11111751179a041717170411560c08595651080c591911
  | 7, 17 => 0x11171904111148111711740c5608085911040c0811081919590c680c67190c19
  | 7, 18 => 0x8
  | 8, 0 => 0x808080808
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 7 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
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
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 304 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 (range_split z4_192 z4_208))) (range_split (range_split z4_224 z4_240) (range_split z4_256 (range_split z4_272 z4_288)))))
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
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1235 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 1232 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1235 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 (range_split z5_352 z5_368))) (range_split (range_split z5_384 z5_400) (range_split z5_416 (range_split z5_432 z5_448)))) (range_split (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))) (range_split (range_split z5_544 z5_560) (range_split z5_576 (range_split z5_592 z5_608)))))) (range_split (range_split (range_split (range_split (range_split z5_624 z5_640) (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752)))) (range_split (range_split (range_split z5_768 z5_784) (range_split z5_800 (range_split z5_816 z5_832))) (range_split (range_split z5_848 z5_864) (range_split z5_880 (range_split z5_896 z5_912))))) (range_split (range_split (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992))) (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 (range_split z5_1056 z5_1072)))) (range_split (range_split (range_split z5_1088 z5_1104) (range_split z5_1120 (range_split z5_1136 z5_1152))) (range_split (range_split z5_1168 z5_1184) (range_split z5_1200 (range_split z5_1216 z5_1232)))))))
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
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1597 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1584 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1597 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)))))) (range_split (range_split (range_split (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))))) (range_split (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376)))) (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split z6_1440 (range_split z6_1456 z6_1472))) (range_split (range_split z6_1488 (range_split z6_1504 z6_1520)) (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584)))))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 387 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 387 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (17221671241177407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129166__k11_aux

theorem PEqualNP.Outside.V_meta_129166__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221671241177407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221671241177407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129166__k11_aux.upper, PEqualNP.Outside.V_meta_129166__k11_aux.lower⟩
