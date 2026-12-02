import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129447__k11_aux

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

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x5151515133333333515151513333333351515151333333335151515133333333
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x9911991133333333991199113333333399119911333333339911991133333333
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x555555550505ffff555555550505ffff555555550505ffff555555550505ffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf3f3f3f303033333f3f3f3f303033333f3f3f3f303033333f3f3f3f303033333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff5555555555ffffff5555555555ffffff5555555555ffffff5555555555ffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xd951d95133333333d951d95133333333d951d95133333333d951d95133333333
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5151515101013333515151510101333351515151010133335151515101013333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbb11991111113333bb11991111113333bb11991111113333bb11991111113333
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff5555550505ffffff5555550505ffffff5555550505ffffff5555550505ffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfb51d95101013333fb51d95101013333fb51d95101013333fb51d95101013333
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (33, 1), (6, 4), (7, 5), (37, 5), (6, 38), (33, 32), (34, 32), (34, 38), (37, 36), (39, 38)]
def r1sG : List Nat := [2, 3, 33, 6, 7, 37, 6, 33, 34, 34, 37, 39]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 38, 32, 32, 38, 36, 38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6d6d47c543157d8
  | 4, 0 => 0xe8dbe48ccba815beb6f5a4a5b418ce34a71197399b5b931976e5fe7b6ebc81c13e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f000000000fff000000000aa00000000fa00000000cc000000ccaa000000aa
  | 0, 1 => 0xc0000000c00f0000000ffa000000fa33000000335500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x41332103
  | 4, 0, 0 => 0x71c0474104710b47a1047609476184761047613461054
  | 5, 0, 0 => 0x76104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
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
  | 0, 0 => 0xfa4c7805bc20ca4ca4b5bcb6
  | 0, 1 => 0x858387cfe4a4349
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0e7803fe40000e40a40036
  | 0, 1 => 0xa40187e7e5bffc9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (33, 1), (10, 8), (11, 9), (41, 9), (11, 43), (33, 32), (34, 32), (35, 43), (41, 40), (42, 40), (41, 43), (42, 43)]
def r1sG : List Nat := [2, 3, 33, 10, 11, 41, 11, 33, 34, 35, 41, 42, 41, 42]
def r2sG : List Nat := [0, 1, 1, 8, 9, 9, 43, 32, 32, 43, 40, 40, 43, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9556708cba969e084da171382f3e1637b28675f40fbd5b10a10be9e
  | 4, 0 => 0xbda03d2a9ce4e59484da17134d45e48743cfa2973869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000f0f00f0000000ff0000000000c0c00000c0ca0000000000f0000000f00a0a0000000030300000303
  | 0, 1 => 0x50500000505f0f00000000a0a00000a0ac0000000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4813247324134163541341332103
  | 4, 0, 0 => 0xa2904a489402413a24b4a2414a2494a4964a5494
  | 5, 0, 0 => 0xa2494
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa56c387f082b5b5083c785a914a4
  | 0, 1 => 0xa427fa45bda858
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36fc187f903240c903e78c900dbf
  | 0, 1 => 0x3627fc0c9db240
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(17, 1), (33, 1), (20, 4), (21, 5), (37, 5), (17, 16), (20, 16), (20, 52), (33, 32), (37, 36), (49, 48), (53, 52)]
def r1sG : List Nat := [17, 33, 20, 21, 37, 17, 20, 20, 33, 37, 49, 53]
def r2sG : List Nat := [1, 1, 4, 5, 5, 16, 16, 52, 32, 36, 48, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6ec817ae
  | 4, 0 => 0xf2c29983d6ebbf24a515c2eb9f0353f577ec0a57531db19e4b506e33407602212f4ed8fc
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c00000000330033c0000000c000033000000330000c800c800c800cb3003300000000c8000000c800022002200220022
  | 0, 1 => 0x330033003000300c000c000c000f3003300330000440044004400440003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xc2404240b4a2704247942708424704470642450424304
  | 5, 0, 0 => 0x24704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xadc0ed8cccedffff12cedf3b
  | 0, 1 => 0xfde523fff0c4312
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9c07f880ce0a9ff8088001b
  | 0, 1 => 0xf9c563fe0fe431f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (6, 4), (20, 4), (6, 38), (18, 16), (20, 16), (20, 52), (22, 54), (34, 32), (34, 38), (50, 48), (50, 54)]
def r1sG : List Nat := [2, 6, 20, 6, 18, 20, 20, 22, 34, 34, 50, 50]
def r2sG : List Nat := [0, 4, 4, 38, 16, 16, 52, 54, 32, 38, 48, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000154000001540002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00cf40eef9b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cf0acea88
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(17, 1), (33, 1), (25, 9), (41, 9), (17, 16), (25, 24), (25, 57), (33, 32), (41, 40), (41, 57), (49, 48), (49, 57)]
def r1sG : List Nat := [17, 33, 25, 41, 17, 25, 25, 33, 41, 41, 49, 49]
def r2sG : List Nat := [1, 1, 9, 9, 16, 24, 57, 32, 40, 57, 48, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584372993]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1f49a5aa
  | 4, 0 => 0xe0a8eabebc812ecc9f1f72ba5e26d8184b3af45d3aad882715c724c6
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0f03030300000000c0c00000c0c0002020202020202028000800080008030003000300030080808080000000202000002020000
  | 0, 1 => 0x300030003000340404040404040700030000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x654a4652945241465844652446247465434
  | 5, 0, 0 => 0x65244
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
  | 0, 0 => 0x38af8ac75fff36c36cf8ac75
  | 0, 1 => 0xc93000308
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x18ffc0e70a4fa4cb6ca40a40
  | 0, 1 => 0x4935b0b40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (33, 1), (6, 4), (7, 5), (37, 5), (6, 38), (10, 8), (11, 9), (41, 9), (11, 43), (14, 12), (15, 13), (45, 13), (14, 46), (15, 47), (33, 32), (34, 32), (34, 38), (35, 43), (37, 36), (39, 38), (39, 47), (41, 40), (42, 40), (41, 43), (42, 43), (42, 46), (45, 44), (45, 47)]
def r1sG : List Nat := [2, 3, 33, 6, 7, 37, 6, 10, 11, 41, 11, 14, 15, 45, 14, 15, 33, 34, 34, 35, 37, 39, 39, 41, 42, 41, 42, 42, 45, 45]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 38, 8, 9, 9, 43, 12, 13, 13, 46, 47, 32, 32, 38, 43, 36, 38, 47, 40, 40, 43, 43, 46, 44, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 8
  | 4 => 176
  | 5 => 901
  | 6 => 401
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf21364ffd4dcc906d1124aa0971e60188dbce07c8326ed6c65246f8508df59f4
  | 4, 0 => 0x6048b42f604084795c5dc8bd5b1eb7c15b174cde5975b2a7572002195323cb9e5315e20750b2a97d4e13fdba4d20db0f4bb8311f4a7267e1495756f748970e1644b529b5446a3cc34038d7f13f1dbda33ee088f63d76f6963c44e3d33b03b97b3ad8d7d43a52126a39042cd138343ddf3774c651373b23a63620a0a9356ef998341044b833a3f431335316b2328646ca327edbe72faf0f3d2e8050e42acbf66b28eeeaf028d5222025756717254fc2ca23023bf820b8438b1c7e9b741c419b0016f88d5416d872a41275fe241049e6810fda62d80f480e5a0e8a4b550a9abe9e09eb38a8080fdedd0781734d060dc6f8019a10bf012c9fcb00f78eec00586500
  | 4, 1 => 0xbc6d8cf6bc30229ab852f939b72e26e7b641cd25b493233db345a974b0a488a1ae95dd0cad89dcf3acebd891ac912d0eab6c204aaaa3cd3ca9b37cd8a8d69f16a7ae143ca5f1a93ea4285c3ba1125b95a0c7b3b2a06936879e2ac1349ad4a1009a25416699fce1e097ee644996ca59e1949da11492c912be8fba88428dcd64cd8c3f605888d51f948869a18f876e87f7828b6f25816b356e7f60cfb97e1c68c57e09510d7d7f50287c4c802b7bb9170b7b63660c7abd6ecd798b836b798b5c0a75dd3d2f757ab6167555d36e75087e5b74c90f056f1d670e6d02adba6a260bd869cb650d697805306429179862bbdf4e62b92b6d61e493f061784c3a60b49538
  | 4, 2 => 0xfdccd3ebfdbd4144fcf4bc2ffbbdb49af959f1a7f8da2872f834d8aaf80a21b4f7ad0ea6f79eda0cf68bb339f598969ff1f7acaeee5e2585ed3ab1e4ead0552aea1eae19e97b0cb3e70829a9e62fa6bee56c205be4c89391e3c0f2f3e16ed472df7baaecdd6237dbdb0578c3d93de3c5d8334d3dd56ff3bbd309ee4ecfeccb7acf149dafcd904a10cbf2de12cb96ca5dcb13dd04ca337682ca138f65c6b3b18bc61b97cbc2f3db8fc282d125c1e58492bfe7fef2bf4ab139bd36120bbd045d65
  | 5, 0 => 0x12c15dc71299d47a1265ac17123a303f121f5f9911fb71e611f3255f11bc8b8f10ed4cd610752dd70fbe9d6a0f9132790f8615460f8140d70e82569b0e10540d0e0202b80d38c26d0cdca6e20cc50a0e0c0ec7600bf24d490be38ca90af7ae110af1ee9b0aa2fc740a350da909eb38a8092d3b3b08fee58c08ba03930893c727086bdb07084c5d34078712050747a637072bae8e0719029706f6f79206bd44670633712f05c685b0058fe4650576dc48056b850704eafea804578f1304391c2803df37fd025d819502358f0c0217ea9c0215b14e020b8c0501da2b9501c6490e01c3f4ea01b99b750187fca4010c5e6f00d9f5fc00c7e50e0076f32d0034fa2e
  | 5, 1 => 0x25de69f025b0f9f0254090942515808c23a151242334049f22289c2b21f6eb2a21c9a7e92156b49520fb511e205ddc192008ff501f4b77d61f2423491ea601331e7b5bb81dddae251da9c9601d3056f21ce30eed1c85056e1bc9bf551ba64fcf1b7d75c61b56f1c91b417f4f1b1f62911aa6f51a1a901da51a53dce41a1515d31a0abc5e19fcdcbd195bcfec1952a6ed193779d51936d6101935e5aa18dd5d5318b469fa18227aa9174a3078174209fa172f4eda16f9a47016e6a6831674fe95163312ce161164ae15aa106a15830703157e5991156b41d91531fd011527a38c1510fed214ef6d5d14e140f4145aa1f0140bcfc213b1a9ea12f3181e12c556d8
  | 5, 2 => 0x38821eb7384a02c23829a47e371896cc36dcd79e36bd335536ad77513620b53d361093a2360bce743605aee43600383b35e3befd35a2d593358cb200353124fa34f386dd34db663f34d1b7473449b2da337bb8df3310b349330ddc2b32cbc3f531883606315d946730c219e52ffcba192ffa3f122fb76ce72f952a3c2f6984462f5055152f2604472e4fc5ed2e1d84272db2aee72d8b702f2ce54a6a2b389eb12b19a1472ae5bdc02ad967732aa29aca2a71859f2a26850f2a1e13e32a05c55e29e94a702995cecc293a6b5528f0d5f72876bd56285d950f284016cb280231982800360327be4b0a2744aa9326dace3926a7a3c12616aa1b25f1d5a725e41d5e
  | 5, 3 => 0x488750a847fc24ae47f10fc047baaf7347b6044a47b0e232474473a0472985db471c85d64685c3fb465a4b9c4658f03e465417d64617139e45f7cdd845722de14544e6f644fc142544ae86fc448b17a84453238543c98ccc4304511142bcbe4542aa1bc242615ace42120dc241ff28fd41e5145141a79759419d3de44170ff044134410240fe226640760a8f4050c54d40134f153feeda5c3fc757a83fb0a4863f70b8463f026bfe3eff049a3e353e473e206e333d6ec7223d06e3c43caa2d903c53f8d03c35b19d3c18f4a93c16750c3ba04c273b7452c73add7e753a9251ee3a6a8b213a48f5eb39ad88ec3952257539516c6038bd19a938b7ae7d38839399
  | 5, 4 => 0x5ae17df85ac1016b5a2e059159d2a21a59ba30df593940c458ecc80658d6ac0b58c72b785887f786585a206b584a8e28578f3b9f57708a57573bf7735733d82856f61bee5640bbf0562cb367561b67c555cbafb455209631549d703d549abc5c548c126e5481b8f95477eafa546b4505543f761d53e412a6531713d1527452c152406c4d522a451e521129625152c96c50525fdb500bcf0f4faaeb414f8eddfb4f89e9c14ed6b0764e8931f14e7e3d654e3f59ac4e00f6864dea04bd4da3bdf14d70eb764d3d153d4cb2f4ac4c7db2ca4bb8311f4b98e9c84b791dd44b02de1c4ad17e074aa79a4049fd11e149b826cb49363c5748dd25c248bb0d304895639c
  | 5, 5 => 0x697842bc6968d2fa6966e7f3692df9a468f5b2d368ad80c3689480c2688ebde368335a6c67d2b180676b5ba2675c47056737645d671b5074663e00b9661d6a9a65ed641a65c7bfcd64f23adc6417500163e50e3b63ca8101639f3866638bcb0a638b5636637a38fb63691bda630dec1a62f8bb2962e890cc62c64a3e6275cdd061dde3ce61bba1236175803160ce85ff608aa3ea606c85b36055668b5ff201bb5fc496ca5f9de47a5f5d58e05f01f5695ed5916c5ecf37805eb5baec5e7105ce5e15a2575d8d95d95d7d88975d647eb05d0c34a75c16f0fa5c0366d05bc9a0d85bc1d3ef5ba028a85b6a4c605b5791405b3f2d405b3ce16f5b174cde5b0ee8e9
  | 5, 6 => 0x7deef3997cbce0d67ca023e27c8521a47bde9db27b50d4d77b40d9327ae575bb7a820a4479cb17f979aaad77793b6f4378d0c53e78cd2b8d78ac3ae277b320a9776f216d7764c7f8770e328a76dd9bb876397b38761748c275a90c2d758a994275624dce74ee791c74bf80bf741bf13473d4e65473c944aa72b3893b72780853722b19b871bfe159714260a87128e2e570c8bddd6ff0b37f6f60e1176f60b0216f57879a6ed965846ed6f5266ec6df206e1112766d16733e6d02adba6c9effbc6c6f6cd26c6afc2e6b6cecf96b6a5fa76b6096ac6b3fdad06b1a38366ae0a6816acfd23f6a746ec86a73b6b46a51b0296a1f0e266a0ac4b669f64cb269895d1b
  | 5, 7 => 0x904c5fa49018ebf88fe4b7e28f9bb6848f373cf38f2822fb8f00cad88e8b84be8dc27d7d8d90c3478d7e08278d355fd08d3319c58d091ad78c8893688c322c8f8bb319d68b1b0bd68a92b5e18a8b3caf8a7c5a3c8a3f56048a21d7c0884ac78a884956538841deac8757185086c3e724867ce0f086483c7285f3f76c85d467c085cfd9bf85cc162f85c5804a85c016518599416a8579d1148450bc0583ad38f283a0c3d3837b2d308338758a82bcaec5829d83cd8276f66d8235100e823245f681fba1ec81bb703b8195e942813860f680dcfd7f80cb147180b0d4f48059acfe8014894d7fc88e8d7fa6dc4d7f4c363f7edb54bf7ec27f947e85d5257e829744
  | 5, 8 => 0x9f71cfa99f4e9d019ec576a39e8bee859e72bdfd9e5c61f79e5c0ad69e105a449dd11c219d6fb7c49cbf3f6a9cb1171b9c8a96099c4c4c169c2757e19be339809bcdf1409bcc4e199bb77e059b8f49e19b60198f9b5c1a8e9a68fe569a3b936599eb08a2998fa52b992cb787988e90979889a3b3985dc5159845a477982961c09824741197e1f93097cdfe4997ba55cc97ac1e04974fea2796fb216696ea092096e9354796b3783c968ded9595f5481d952f787694f2743e948a2d319425613e93e9ae1493df078393cbcebd93b5cbb1939cbeb6938ddf0a93415b3f933e281392c834cc926cd155924ac776921e65e7921878a291a9c25091992ddc90f5ae67
  | 5, 9 => 0xb4646214b4505e97b4215c91b3aa9ef6b371c3aab2ff378cb2b394a1b2881243b2471092b1ef0574b1c98fe1b1852f25b15f4361b0933e94b00a06e2afef78caafade1c6afacdb33af956411ae12b8bdad97e301ad675019ad5297d7ad3d8e77ad0beca2ac2041c3aa8fa432aa4925f1aa436210aa310553a9f00233a9ce8435a99c7068a950621fa934affca8b4ca2fa8880f11a8446f49a78d6fd9a72ed2e6a6ddd51aa66a9c3fa5ec3c21a54bb16aa4e4f122a49e7f3aa4359a36a42759f1a3cd5079a3ae2370a2e10f43a2861990a1fcaf6aa1f0493da1da42aaa18757fea16c7614a15cba82a11eaed1a03f3360a039c565a029cb109fbc9ef99f7c2423
  | 5, 10 => 0xc40c2708c3fca8fbc3bfa4c3c38a0791c35ecf9fc31e9127c3036c28c2fa7688c2c6cc47c2b046f4c2894aaec22de737c1e33271c1e31ae7c1d63109c0dae4c1c07fa09ec052c6c3c03712ecc00c174dbfb6f597bf52b0f5bf209405bf199029bed306cabddcefbcbda1d84bbd7bdb4ebd36120bbd2303eabcf56df3bcd14cb6bca2d123bca066bcbc31140ebc0fc686bbf56ee7bbdb630fbb4e95fdbb415b28bab7bc09baa34479ba3f8b28b9d09e75b9c29e7cb9aafa28b93da19cb852f939b7fd28bab7f650a6b7ebf731b7bfb851b7b9d363b791aab5b75d7356b7453f1eb689e016b6213712b5cbd4efb51efc35b4f10043b4d5d32bb4d30745b4bdd8d5
  | 5, 11 => 0xd8e9ba98d8d4a0b3d876cd4bd83b562ed82c6218d7340028d72813b6d6434ab4d64279c2d5ab059fd52cabf9d52a6487d4940f4fd4683e24d40cfa48d3dd3c63d3506561d2c67f9ed29b70acd2883dd7d265aa47d1d22df4d1c6e6c2d199f7ead13015d6d0a01b31d08c4aa7d06b7e05d0661d9dcfa67511cf9fd227cf836805cf340f32cebff2b7ceb37f15ce4561d0cdddf4eccd829175cd334a29ccb19334cc8f753dcc33711ecbfebefacb965b04cb7f5ab6cb6b1e10cb5a03b1ca707ed8c9fcaa26c9e1b182c9d7580dc9b13828c94d1c97c8800d79c7ff2b8fc7e684fac7110009c5bdfd93c57fd680c552e907c4f356d7c481ef64c444ff07c44398a1
  | 5, 12 => 0xebe41d4deb8f2a81eb6ce7d6eb1bca3feb1517f9eacc6fa2ea239fa1e8bd0804e84eeb48e8149a49e80edf9ce7d665d6e7d5b861e7711965e717772ae6d7859de6bd7b5ae634d296e575ee86e547c4e6e4c89391e4a0593ee49a1c49e48a8095e482cbdbe45af6f6e43552a9e4160ce3e3d9ef32e38d644be2b9b57be28ab176e21348bbe1e7cbd7e1cca139e1be5abce14a81d3e11515cfe0ed3e26e0ad7481e049da9adff8fee2dfc955c8df90ce28df4d8796defe4631deed02f9debee90fde0ec465ddfdb454ddea1fd6dcd4d230dcb1e619dc5112ebdb4c9e03db2522cfdb124b86dab62ffbda06bdc4d9dbd03dd9a72b47d982f2afd98186fad964ebce
  | 5, 13 => 0xfe73a596fe461d0efdd33c8efda5d19dfc96f5bffc5c8675fc23210dfbccc997fb9bc7a2fb2a73b2fada2998fa7c8a42fa6469a4fa1dd01af9f82bcdf9be67b3f963043cf92659b3f902d806f8df4076f8ca3d27f8168604f7ad0ea6f7aaa4fbf719cdbef711396bf7110f4ff6f39cd5f6a8664bf620b385f5d38398f5997170f58150d2f4e81e19f4958ae8f46a9c21f4324948f418ea53f4171c30f4002dcbf3bda677f3147394f2cbe779f2898410f22e2099f1f7acaef1a8bac6f17d7779f17ada3df17ac392f13552dcf076a803effa0cd8efaf8874ef1be4daef0a9c04eea3818fee8cbe39ee315ac2ee2d9775ee01d9f6ed507f19ec99d77fec66020f
  | 5, 14 => 0xff8128b0ff4aa095ff1e67d0fed4d303fe8d4a34
  | 6, 0 => 0x23941d5b237793bd2343e7cb233f25562318092d2302ae79228b45be21de4b082156b495213471ea207043811facb8561fab471f1f7033c91f14d0521e8492181dc9851b1d31ca8b1cfb32361c85056e1c5f9d8d1b02b49f1a901da519fcdcbd19e066be19a17946198a91a4176629e414f99a1c14de6d0414bc681a140214ae13c2256f13003ada12a2c9fe12550207117b9b0a115886ef112d08c50f49110e0e7023560e0202b80d8a78630bde243f0af1ee9b0aea335409e86dfb09dfeacd09bd6021098d0a84097b227808f80a7c079ed671075a67fa06a6168f0641460f0628cfec058fe46505427a1e053fdb7b0514ee4f0352024a03015179015de518
  | 6, 1 => 0x54ddcc1a546b4505532edde45191496950ec74e050d3c3544f36a8fa4da364de4d81105f4d09940e4cae30974b8a6aaa4ace58f54a9c29114a69887549b826cb4970cc8e48e71ff147baaf73470ecbff4617139e45e89c5644653e4043c98ccc43aa6ef041ab16bd3f84ea353f42ac8c3f1ea62c3d6e2c573c6da0a33c18f4a93adc66a738250ba936b08dcd3654b14c3602a4dc35f94dd535ad773a35330ced34aa464b348f1933348c761633ec86d533196ed132320ccf315a125c30e710b830a1b3ac302f8ce22fbfb5e12ece6e812d532f8b2be83d992ac37c4c2a8e380129ce8d8626e19bf926d517cc26cd203e25ed758a254090942512194c23f7e924
  | 6, 2 => 0x7923caef776f216d7764c7f87738891876af78627620d9db758254c275536342752a9aed7436c2fc73dd32db73774c1c735d5bff719924807167d63b713dc1096eef96c16e94334a6dfce96c6ce020e06c84bd696bca2ef06b6a5fa76b4aab856a28706a697534116968d2fa6919d09a68028e1467cd6ed1678a9d1c676c2a316750fd1967243b1366e558d1643bcb1264175001626ee82d610028c560e5074d5ef358bb5e850c2e5e6ee5bf5e3e476a5d0c34a75cdb44d75cb65ad25c5547a35c1e4cd25bb97c525ba028a85b081aa85ac8c95f5929e4ca58fce16358fb8eb35802747a57d695dc57d3fd3257be753e573077e956b903125580c95555659c3d
  | 6, 3 => 0xa69047f1a63891bfa58c2fe5a49e7f3aa426fadaa3ae2370a37fac28a352bff9a32448b1a145a79aa102a0ed9fa9b1759ee902d19dfb7ec59db35b619d28767c9c2ab6e09b8f49e198fa57c1984c2d2e9774e46f96ac91619669057395b1f229958f6af2934b6f3191de7b0e91b53ca1915af28d8fb2ad108f977ff88ee030b88d990ef48d56c5b38cfb623c8c0846048b7adb1f8b778fc18a3f560489bd03a7888d80a68872538e881bb42c87659d58875bfda486e3004086d2489f85a5f07884b26fe5838b533f8338758a823f9d0e8151f4be7ffebd7f7fa40e6c7f3856a27df55b907df175d97cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27a2ae742
  | 6, 4 => 0xd08351f3cfd813ffcf99e309cf73437fce512dc7ccb19334cc5577a9cc33711ecb6b1e10cb0b42a6ca707ed8c8dab24bc8bf8533c7195db3c70e3ce8c1d923f7c13068fdc066cd23c052c6c3bfeb6912bfbf85dbbeb3f465be3cbf05bdcaf761bd4c0d55bd1ea264bc0fc686b98a0a69b970fc94b83c4765b7e37ecfb79f8e82b784616ab6929e85b656a56fb6213712b56b9880b49d7906b4931f91b37fd439b317d927b2fcac0fb2d69316b2bc75b0b2a14898b0b497b9b097d676b0165ac6b001872daf9cb6adadee48b7ad7aaabdac515e29abded2d6a99c7068a96dafd6a91e7c5ba873e607a8640d78a848e060a835d8cba8076183a7a8cba9a6972a93
  | 6, 5 => 0xf71d06d6f57e7fabf4e5db48f4a9f5c1f365579cf34f8eabf32b91a4f323c4bbf2cc3d2cf2898410f2168b1df1fb5e05f08203e5f04eb8d2efe9e852efb05c7bef72843cee03d179ed7d5891ec5e1b31eb07a135eaa90256e7d665d6e77b025fe6ebda8de645f105e55cee25e4de95fbe412e5d9e31a21ebe2acd566e27e5e1ee1e8a0f2e1db9dc7e1ccd6d3df5e157adf321008df16e2f0df139509dd60eb97dd229a27dd058820dcbcbfbbdc5b3683dbed0874db97fcc7dab582fada8bdfaeda307c37da270f2ed9b7ad58d975ad84d9437609d8bda17ad7c2ee4fd56ef53ad4683e24d443cbc0d3c484d3d3ae3228d37ae575d2ad1fe8d1aae6b7d0d157b6
  | 6, 6 => 0xff34a24cfdae0f0efd993efafd811e5cfd31b98dfcfb5a7dfc6d6beafbccc997fb6b3818fb2154dffb1f86a4fae6c8c2fa8c0fccf93e1e1ff92659b3f8caf63cf7a8169f
  | 7, 0 => 0xef3886a8e9475e4dddfd62dfd975ad84d91a4a0dd37ae575d0d157b6cec1e1d5cb56f506bcaa8a54aeeb5503983672418dc9fe8e8151f4be7f3856a27bde9db26bca2ef067219c705b081aa849b826cb3f42ac8c3c6da0a33c08d0233b576e7918745f7a14f99a1c14de6d04058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc440000cccc55550000ffffcc040000ccccaaaa0000aaaa05050000fffffafa00000000dd550000dd55cccc0000cccc
  | 0, 1 => 0xff000000ff0000aa000000aaff550000ff55eaea00000000f3f300003333cc000000cc00aaaa00000000f0f000000000
  | 0, 2 => 0x333300003333ff0000000000aaaa00008888aa000000aa00ff000000cc00fa0000000000ffff00000000eaea0000eaea
  | 0, 3 => 0x888800000000f0f00000f0f099990000999900cc000000cce0e00000a0a0fafa0000aaaafa000000aa00f3f300000000
  | 0, 4 => 0xff000000fa00ff000000aa00555500005555f0f000008080fefe0000ccccaaa00000aaa0880000000000eeee0000cccc
  | 0, 5 => 0xff00000000ff330000ff33ea000000ea00aa0000000000aaaa0000ffffff050000ffff00ff000000fff0f00000a0a0
  | 0, 6 => 0xc8c800008888f0f000003030c8c80000000055550000aaaa050500005555cc0000000000c0c000000000fafa0000fafa
  | 0, 7 => 0xc8000000c800ea000000000000aa00000000fa000000fa0000fa000000fa15150000ffffff550000ffffaaaa0000aa00
  | 0, 8 => 0xfe000000cc00880000008800ff000000fffffa000000f000fc000000fc00ff3300000000f8f800000000f8f800008888
  | 0, 9 => 0xff5500000000aeae0000aeae888800008888ee000000ee00af050000af05ee000000cc00ff000000f000fa500000fa50
  | 0, 10 => 0xc8000000000033330000ccccff7700000000fbfb00000000aa000000ffffaaaa00005555eeee0000eeee555500000000
  | 0, 11 => 0xcccc00003333ffaa0000ffaaa8a80000a8a800fa00000000fe000000fe00ff050000ff05fafa0000a0a0666600006666
  | 0, 12 => 0xff110000ff11fafa0000fffff3f30000f3f3505000005050050500000505aa0000008800ff0000003300ff220000ff22
  | 0, 13 => 0xf0f00000f0fffff0000ff00f0f00000f3f3ff330000ff000c0c00000c0c00000000ffffffff0000cccccccc00000000
  | 0, 14 => 0xf8f80000f8f833330000fffffafa0000f0f0eeee00000000555500005500aaaa0000eeeec8c80000c8c8f0f00000c0c0
  | 0, 15 => 0xaaaa0000a0a0008800000088aaaa0000aa88d0d00000d0d0f0f30000f0f3ffff00008888c0c00000c0c00f0f00000000
  | 1, 0 => 0xfff000000000ff550000ff00f0f00000f000f0500000f050ffff00000505ff440000ff440e0e00000e0effff0000aaaa
  | 1, 1 => 0xaa000000ff00f0f00000ffffe0e00000c0c0ffcc0000ffcce0e00000e0e0aaaa000022225555000055ff00000000aaaa
  | 1, 2 => 0xff3300003333505000000000f1f10000f1f1c0c00000ccccfefe0000000000ff000000aaaaaa0000afaff0c00000f0c0
  | 1, 3 => 0xee000000ee050500000000c0c00000ffffff000000ffcc50500000f0f0aa000000aaaa00cc00000000f3f30000f0f0
  | 1, 4 => 0xf0f00000fafaffcc00000000ffff00001111f0f00000fcfcdd000000dd00fbfb0000fbfbcccc0000ffff00000000cccc
  | 1, 5 => 0xe0e0000000000707000007070f0f00000f00fafa0000f8f8000000003333cc440000cc44f8f80000f0f0ff000000ff55
  | 1, 6 => 0xfafa00000000eeeeffff00003333ffee00000000ff000000ffaaff000000ff33fafa0000faf0cc000000ffff
  | 1, 7 => 0xcc000000ccccfffa0000fffaf2f20000f2f2ffaa0000ff00dddd0000dddd444400004444ff030000ff03fafa0000c8c8
  | 1, 8 => 0xaa220000aa22aaaa0000bbbbaaaa0000a8a8ee0000000000bb330000bb33cccc0000888800ff000000f0040400000404
  | 1, 9 => 0x5555ff5500005555fcfc0000fcfcf3f30000ffff0f0f00000c0ccc000000ff00151500001515333300000000
  | 1, 10 => 0xff000000cceeee0000aaaa111100001111fff00000fff0555500007777fafa0000fa00ffff00005555f0fa0000f0fa
  | 1, 11 => 0xf0f00000f5f5fffa0000ff00ff000000ff0ffaf80000faf83737000037370c0c00000000aa000000a000afaf0000aaaa
  | 1, 12 => 0xfffa00000000ffff0000fafafefe0000fefec0c00000f0f011110000ffff00fc000000fc050500000f0f777700007777
  | 1, 13 => 0xff330000ffff404000004040bbbb0000bbbb222200002222aaaa0000aafff0f000005050ff0000005500555500005050
  | 1, 14 => 0x555500005f5fff770000ff77fac80000fac80f0c00000f0ceaea0000c0c0c8c80000c0c0fcfc00000000bb000000bb00
  | 1, 15 => 0xffff0000eeeef0f00000f0fff8000000f800aaaa0000aaa0ffff0000f0f00f0f00000a0affaa00000000555500004444
  | 2, 0 => 0xf0f000f0000000f005500000055fffc0000fffcffcc0000ff00f5f50000f5f5ffff0000fcfc003300000033
  | 2, 1 => 0xffee0000ffeeccc00000ccc0ffff0000ffaa030300000303fcfc0000f0f0cc880000cc88cccc0000cc00cccc0000c0c0
  | 2, 2 => 0xaa880000aa88ffff0000ffcc0000000000ffffff0000fff0ff880000ff88
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60001c60d06000c100704982c14093010140860803818c0a0401980802003
  | 4, 0, 0 => 0x780800224040001221407820401f40883c3c1d401000081c40786c000940d06400094078601217407820000640782c000940b0200015401000121440980800044010480009408840000e40780012034
  | 4, 0, 1 => 0x40005806407808002b401048081741500008034078102e03414000122940882c140440b0a00009413808000440d000121441300800044078084a1740680800044040801409407890000941180814044
  | 4, 0, 2 => 0x1000082c4000280803401000080e4078a000064098200009401000082f41700808174040242e2940780800154060000829417020000940101028174060b40004401000142540b020121740b03000044
  | 4, 0, 3 => 0x682000094078d8000940400014064150080004407808081740b060000440788c6a044078780034401000122c40780012334000c86209404000121c40786800094078200c174088c0020040782c12174
  | 4, 0, 4 => 0xd000122c4040242817404000123d4088780e0640600008144010f0002540100014044140001214401000083b4078081217407800083a413020000941c8200006407830002540780800384078006e094
  | 4, 0, 5 => 0x78681217422808000440111000044010004a2940b00800254218080004421020000440790400094079000009404000120e41e00008034010007e044010001409404000122f4060f8000441702012174
  | 4, 0, 6 => 0xb0200006407830004d401130000440880096044078d81217404128000940d00014094248080004408920002540b06008174130a0000940111000094000100629423808000440b000080340100008464
  | 4, 0, 7 => 0x795000044078004a0340b0080004414000122c4078006a094088780e044010f0000941c820000940f0001253401028081740787800524040000c29407808a24d407808005042787800064088009c144
  | 4, 0, 8 => 0x1028034078a012174078780856401000122940400012464090000803407860000940b008000942282000094088780e0940402458174010002825421020081742a8780004401000082940104800254
  | 4, 0, 9 => 0x6000140440b0680009404000280642d00800044010f008174078080025408834200040413000094140001409401064000440780800064079640009407830081740883c3c58401000ae0440892000044
  | 4, 0, 10 => 0x786800064010102e2940795008174170080004407878be0440b008081742f03c1800407808005d40100008144278780009401000085c42d8080004407800080340d0001229406808002540402812174
  | 5, 0, 0 => 0x883c000935a84460000a09541e6500010d4a690f1a0640450899c3c000228441e6600011422163280008a1107810c817518008780002284478000218d422280001028a110f0002a6250883c04040ba844c21e0205d422600f00008a080001012145
  | 5, 0, 1 => 0x883ce00004a8441e08000ad41e3000024d4a1100024586f508858600004a844bc0f080014225a0f00008a113280008295088f03c040ba9b81e08000254220f0f0004aa110f130081750883cda00022844d81e000114220f0f0803ea110f08014045
  | 5, 0, 2 => 0x88343c0012a8441e770205d42208020502ea0f0f00012765088c0000914a8441e1e2805d42208000284aa11079d41217507878e8000228580004379a94220f0f000e6a000782000064348583c6802283c3c00391a94221e0002442a1100028e2045
  | 5, 0, 3 => 0x883cf80012a8443c20050254220f3d80008a0f18000566a508820000417a8780009161a948a1e00094d4a7a0787800095088b810040ba8444c1e0009542200051e412a11000280878500010de293528441e0800055422750002808a690f1a008295
  | 5, 0, 4 => 0x4183c3c00022845041e000114220f000e0dea0f00010c66a50883c82000228441e400001142c300100008a110b000086350883c000440aa001e1e0485d42208000101ca11078c0007f50887800043f2844000a021914220f0f000faa110100014045
  | 5, 0, 5 => 0x8800086314a83c3c040b9a94220f0f2282ea0f0f1d00009507878e80026a8441e1e0022543c003402428a0f0f000568854383c3c0004a8450c1e0009542200388fc08a0f001e44a6a50883d0a0012a83c34000202542216001e44aa1106a1000045
  | 5, 0, 6 => 0x780800040ba8443c00051414220f0485cdea1122800f2045089d4000a04a8445c1e00011422003c89452a6907808000450883c60000328441e8d000255180f0100008a1107998002b50883d160012a8001e02000110220f380002aa300100008295
  | 5, 0, 7 => 0x8a38000414a8441e1e002454220f180004aa1107a40000950883c34040ba8443c141285d422003c8108ca0f01078002550f000088f35283d1c00021a9422164700008a0f0f000706a5079d116000229a41e0834011422770002808a110f144144d5
  | 5, 0, 8 => 0x89d4880002283c0025321a94221600094c8a00078080009408878002517a83c3c090b9a941e004a010d4a110b0781217507a4c3c000228441000048b14222e0f0942ea800f000140950896860000228443c00022494221e000b00ca11180f008175
  | 5, 0, 9 => 0x8898500002283c3c000200d4220f328004aa1100094c829508834600012a8451600020514221e0485c52a110f0004a0e50b02000043528445c1e00025422970f00008a0f181d0000450883c00504b2800f2040a1a94d20f381a008a1107a5400045
  | 5, 0, 10 => 0x2000090a20083c00020515381e00010d4a11078000c9b50887800044d283c3c2b0b9a94221e0001132a11078a00009508878002b0a283c100004935422130f00012a0800010526a5010483c0002283d1c00049a94220005024dea1107a6000045
  | 5, 0, 11 => 0x883c60002ea844ea44000254220f1b0102ea0f00094de6a50787942045028442c00129bd4221e000113ea1107820003850896c60000228441e00022794220f0205cd6a0f00274086a54183c60000229a41e1e340954221a0002808a1107878fe175
  | 5, 0, 12 => 0x883c3c060ba8445c300001141e1e001a012a690787808765088004a6f14a8443ca30009543c0015a3cd4a11079c00817507a38002b352878000a049a941e300205cd4a110b0c0081750883d44040ba8443c000a8514220f289c408a1126000f2045
  | 5, 0, 13 => 0x899400040a2844c01e0205d4223c001c408a430f000086a5078401800022844ee00021194220f289e49aaa5078780004508878a24d2328443c00048714220f001e4a0a11180102e2950883c10090ba8441e0c000114224500010dea0f52000086a5
  | 5, 0, 14 => 0x88b8ca00022878000a159a941e1000010d4aa607878000950885820000228441a1e000114225a00010c6a0f328102e6a50884c3c000aa8442c650205d422131800008a11000108c6f508828f2040ba83c6002000954220f00094c6a160f0004a6a5
  | 5, 0, 15 => 0x34878d0040a2a001e003c8254220005010d6a450f000086a508aa03c0002283d263000011422650205c52a1107a9c0004508878000a3fa8446000048514bc0f0100008a11080b4000450f0004a293528441e1e1285d4221e00010a6a113607808175
  | 5, 1, 0 => 0x883d1c0012a8200004048b143c0002118d4a1138000140450003c340004a0c0000a021a941e1e3a0102ea8007808000450883d5800022844043c00011400040a1bcd4a11078780009508840000414a83c3c68022ad4221e002a84aa1107aa400045
  | 5, 1, 1 => 0x4183c000431a8441a1e0002541e745780008a1107800a0645088c000040e2844100005025460020900008a110780008ae507800d03104a83c60000200d4220d0f0942ea110780008ad508878000a03283c3c0034055422860f00008a11078006a045
  | 5, 1, 2 => 0x883d520004a84400790a095422b20f00008a450f000126a508878a24c26aa001e7500025422260f00012a111c878000651800800040a284400040a18d4220f5880008a1107878002b507800e2043528442c00388114221e002c008a6909878d0045
  | 5, 1, 3 => 0x885800043c2845661e0001141e7500010d4a110b1d4000452487800043528449e1e000954d20f0400012a110f000083d508800e20414aa301e08000254224c00010dea0f14000080950782000253528441e30000894220f480102ea110b02000255
  | 5, 1, 4 => 0x885804000228441e7728935422450400008a1e3a00014045088b83c040ba8441000128a556a0f0f00012a0f18000d00950782000090ba8441e1e0005541e003c824d4a1107a14000955a03c3c0002283c00043c1a94000f010102e8110b000f2095
  | 5, 1, 5 => 0x7a38081735284414040b9bd4220f0c00008a450f000566a507808a20002283c3c00022d94228e0001028a11001e41229508800087814a8441e51269bd41e0002190d4a110b000086450883c005037a8441e8b00025422750001052a0f01000086a5
  | 5, 1, 6 => 0x889860000228441e301285d4220f140102ea11079940004508800086414a8f03c00021a941e08020242ea110787976ba508ae43c000228441a30000114220f5c00008a1e26000086a508808000414a844261e0205d41e1e000116ea110400008465
  | 5, 1, 7 => 0xf0017e043528441e3000025422271800008a110b078005055f03c04000228441ebd00011422000a094c8a0f3a800126a508858ea0004aa001e00049bd48a3000010d4a110f024281750887800091eaaf01e080002543c003402458a0f001e4566a5
  | 5, 1, 8 => 0xf0280817352844861e000954222e0f0242ea6907878d004508a5c3c040ba8443c00023054220f560002aa110787800725079dc00043528442c77000114100002050d4a0f0f1449a6a50883c000460283c04001a811422160f1449aa0f0f000a06a5
  | 5, 1, 9 => 0x400583c0004a8443c0061811422420f00008a110f0102e1c50883c200012a8441e980205d4221e000241ca1107800f2065089dc000414a8443c51268a54220f328942ea0f0f0018409508878005014a844ea00048a54000200028088110f000122f5
  | 5, 1, 10 => 0x78c004000228441e000218d5001e0002452a1114000140450883c3c006328440014129bd41e08000243ea0800028080950883cea003fa844921e001fd4220f0f0018aa11078c0002b5089143c0012aa38000a021a943c746200008a110799400095
  | 5, 1, 11 => 0x88c0000417a8445c300205d41e1e340242ea11079d4000650883c3c040ba8441e300005541e00049bcd4a110b000126f50883c000464a9a41e1e3402556a0f0f01190a110f00008c750882098000228443c002309542230020502ea111800014255
  | 5, 1, 12 => 0x200009162044ca040a05d4220d001e44aa0f0d000086a50885834000228780014129a942230000101ca1107800e22550883c105126a8440009378a54220f0001196a1107820005053483cd03102287800ca021a941e74001e408a110f00154045
  | 5, 1, 13 => 0x78c0040004a8445c650205d4220f00024c6a110d000082950b07800093528459c1e000954220d0f0102ea1108000081452f03c100004a8c07800021a94220f4700008a1107b34e20450883d980002283c6000022dd4220f0002536a110402808175
  | 5, 1, 14 => 0x3483c3c680aa9a41e30340114221e0001076a1107808002550f00012293528441e1e0485d4220f0025008a0f0f000560954003c100004a9143c040b9a94220f00094f0a1113078081754003c3c000328441e750009541e00159bcd4a112487800255
  | 5, 1, 15 => 0xb078002b3528445c003c8114223c0f0004aa4547000086a50883c000637a8443c4c000954224f0f00008a1e001a0140956883c100012a83cf2040b9a94220f428102ea110b1e4081750788c04000228001e2800025022d0000101ca0f0f00012cf5
  | 5, 2, 0 => 0x883400253228441e85000e141e0200010c6a110787800d3507800086b3528446000048b14221600010d6a11001c40814507878007f3528442c1e001fd4221e2500012a1107b4800045089e4081714a83c1020000254220f4700012a1107a2c08175
  | 5, 2, 1 => 0x8800086b14a8441e004e811422163800008a1107800080350003c18000220443c003f8a54220f0013808a11079dc002550b0c00004352845381e0001142208000504aa1109800f20450f00056293528441e1e1585d43c742600008a111c87800045
  | 5, 2, 2 => 0x7878a27426a8c00004149a941e0800024d4a11078c0081750883d62001c28442c0800025422003c82428a1100010287850787800063528442c1e00019422750001028a1101048000450887814250ba8001e080485d01e020f0102ea0f38000086a5
  | 5, 2, 3 => 0x883c160002283c3cd6000254221e0205c5ea1107a900004508878000614a83ce800021bd4220002050c8a11078789ad5507820a20004a8440400020514221e000ad1ea1138000082955a83c3c090ba8441e8e000ad4220f0f0542ead40780800045
  | 5, 2, 4 => 0x883c00046d283c3c00129a94228b0002808a111c878000950883c30040ba8441e30000e14221e001fdb2a110f0102e0e508834002537a8441e006c0114f4160f00008a1104000122950887800046ba83ccc00021a95a20f0f000a0a00051e4086a5
  | 5, 2, 5 => 0x89143c000228443c510a1354220f5e8102ea160f1d000045088780014282845ba1e00011422750002428a1107b700004508878000a15a83c1000159a94221a0c80008a110780008db50000878000220441e650205d422003c81038a0f0f080d0045
  | 5, 2, 6 => 0x883c100003283c00683c825422301e0004aa110f000141550f1d0000414a83c0817379a94220f0d0004aade078080004508858081737a8343c00129a941ecd0100008a000400014094088c000041da8083c00050114220f180242ea113b80008145
  | 5, 2, 7 => 0x8878122c0ba8441e1e28b8141e020001006a0f04000088850883dbe000228441e650485d41e02001a008a0f0f080d00950887986040ba8440817378a5422420f0102ea800f00012145078780006282844861e0002541e02000104aa1117000086f5
  | 5, 2, 8 => 0x89143c0004a83c60020205d4220f0205cc6a160f0102e6a507801c804352844881e000254220d001e408a0f0f00008e3508994000a0228441e00388114221300010dea110f00008e250883c200004a8441e100013541e9000010d4a110780008e15
  | 5, 2, 9 => 0xf0102e29352b9c1e1e0001142230000fc08a11079d4000457303c040002284460000502548a003c810d4a1167078000450883dca710228b83c00021a94220004850dea1113000f20450887808c70ba8441e791285d41e66000acd4a000b00800044
  | 5, 2, 10 => 0x987800043528441e02000114221a0001028a1107878404d50883c002535a8001404379a94221e008004aa1647000086a507820e8000229a43c6805011422e90f0004aa80078a00009500008000414a0441e1e003a14221e000248ca0f3a800d0095
  | 5, 2, 11 => 0x8800086f0e2a380004149a94220f470102ead10782000045078c000253528441e0004b8542216180004aa110787800eb50883c3c380ba8448a1e000ad41e2800010d4a110b0a0000450890c60000228441a08000954220f750004aa160400008095
  | 5, 2, 12 => 0x89243c0004a8c00400050114220005010c6a1106800086450891460000229b81e02000114220f001e456a11180004a295088a0000414a8200004048a5422ef0f00008a11078004aee50f00012143528441e00388254220f0f3b5d8a11079c000255
  | 5, 2, 13 => 0x883c00790aa87800040e1a94220f0100012a1118000084650782008173528442c080205d4221e780102ea11079dc00045089e408140ba8441e1e289354220f129902ea1100028f22550883c00093c28441e1e001414221e002fc08a11079d400095
  | 5, 2, 14 => 0x8878980004a8780068190254220002050d6a0f01000e204508820081714a8440079020bd4221e001fc28a1e00011346a50883de6000228445c790205d4220f003c808a0f7887800095088b81000022878002b0a1a94220f00024c8a0f001a0126f5
  | 5, 2, 15 => 0x887800140328441e1e0022941e750100008a1107a10002550883c00047a28441a00021bd422700001028a3000010286a50884c10000228451c000501141e08000100ca0f0f1d00025508800f204072a001e1e000254223c0f00012a110687800505
  | 5, 3, 0 => 0x883c3c007ba8450c1e001414220005094c8a0f0f00012a050887814090bab9c1e3000011422491800008a4500010de6a50883cee0004a8441000048514224c4580008a160f000d009508898000437a845ec1e000114220f1285cdea1107bd400045
  | 5, 3, 1 => 0x10f03c000228343c00021a95f20f0400008a110787800f850883ca28b26a8442670000114220f480004aa1106a100025508a083c0012a8441e0b0205d4100005010d4a1107bcc00095400983c0004a9a41e683c8114220f003c812a1e001a012295
  | 5, 3, 2 => 0x88b83c0012a844ea00020b142200190c408a0f53800086a50003c040012a044604c000115f60f0100008a110780008fa50882000040e28983c00021a941e1e1285cd4a1e00010a66a5088583c250ba83c100004819422430f0102ea0f7280800045
  | 5, 3, 3 => 0x883c605126a83d1c00129a94220005094dea11078c00050507a1400043528580079021a9422450f0102ea110f0942e2953485810000228441e00020cd43c740001028a0f0f000126a50883c002b37a8440079048b14220f080102ea0f3a80800095
  | 5, 3, 4 => 0x883c340004a8441e1e003f143c0058010d4a11170102e6f507820006804a800f204149a94221e021182ea11078002a6f50883c500012a83d1600021a9422164580008a0f0f000d0065088c014040ba83c100004895422130f0004aa11020502e6f5
  | 5, 3, 5 => 0xb0083c000228443c0100011422750002458a1100010de0e507808000404aa001e300002541e02000109aa113bbf400045088c0780004a8451600020a540002090000880f0f000566a5088583c0015a8001e000200d02200021bc5ea1122a3800045
  | 5, 3, 6 => 0x88583c000aa83c6000021a9422100002808ab30f000086a50883d44000228441e001b81140002000102881106820000450f01028173528443c00158a542265050102ea1107bf8000450883ce2040ba878000a129a94220f001e470a000b02000094
  | 5, 3, 7 => 0x4700008143528443c000a8a54220f3c8242ea11078102e7850883cea040ba8780004179a9422490f0102ea1107878000652282000043528b83c040b9a94221e0009438a00040001229401078000414a8444c08000114220f040942ea0f0f0002a6a5
  | 5, 3, 8 => 0xf0d008000450787800092828780004071a94d20f34010dea800f000122c5
  | 6, 0, 0 => 0x883c3c0012ae9900110b078000460883c3c001285d8dc11078c0000460883cea1e0002581e1e001a008096348441e1e000958228c07878002560883c3c0061011800110787800255078794200021a98bc0f0f000086a67f8441e1e000118220f72878000460883c3c00020898001100028f2045
  | 6, 0, 1 => 0x7d8441e1e000258220f18000e20460883c0004379a981e1e00010d4a062283c3c00021a98220f0f0104a176348441e1e3401180011078102e6f5400443c00020a5800110687800255088341e1e000118220f66878081760003c3c74000114221e28930000464003c3c00021a98220f3b87800046
  | 6, 0, 2 => 0x8b343c00050118220f1800800046088583c00021a98001117078000450887800040a05d8225e0782000046000001e02000110000f0f0102e6a50883c3c00022ad800110b07808175348443c00020518228c07a40000460883c3c00020258220f0f000084d60883ca200021bd8220f0f1a008176
  | 6, 0, 3 => 0x883c3c000233d8d211098780004608878000a020958220f0f000124d60003c1000020254220f728c000046088c0781e000118221e00010526a60003d1c00021a94001100028086f5088b83c000205d8220f0f00056046400441e080001181e1e28800086a6088583c5100011800110f0102e295
  | 6, 0, 4 => 0x443c00020714dc110787800386000441e080205d4d20f0f000d0046808441e1e000118001e00028086a50883c3c00023218220f0f00009006370441e1e0205d8220f0f00008156000443c00048514222e07878081760887800680501180011078c0002557d8441e30000118221e2880008296
  | 6, 0, 5 => 0x88c03c00020a58001118000081450883c3cd60001181e300f000086a6400441e1e0009582216180780004608c101e1e000118220f04144000460883c6000020258220f18000084d608c0c1e1e0001196a1107878081760883c1000021a9822cd2187800046089781e1e000958220f8107800046
  | 6, 0, 6 => 0x883c3c00129a9900110f00008146001143c00021a94220f001a0f2046000441e1e1285d5f61107878081760883c007902095800110687800045078780004352218001104000140450883c3c00022e98220f0f00008176088780004048b18220f0f00008ec6348441e1e000118000f0f000d0095
  | 6, 0, 7 => 0x400441e28000118001107878002b50883c3c000235580011001e40829507878a274000118220f0f001da0460883c3c00024158220f0f000121760883c3c00020e18000f001e4086a5000442c003c8114220f0f14400256348441e1e00025822bc078780004608a301e1e00025800110787800095
  | 6, 0, 8 => 0x348441e30000118228c078c000046000441e1e0005540011078c0000456a03c3c00021a98220f0f000081f608af01e1e00025800110f01028175000443c00050954000007820000947d8443c00050118000f01078000450883c3c00024198220f000104a6460883c3c040485d8220f0f0109a176
  | 6, 0, 9 => 0x8878000a021358220f0f284000460883c0068021bd8220f000104a6f6000441e65000114220f1807800256000443c00020394220f0f0004a5060883c60000205d81e8e0f000086a608878a20002051800110f000082f5000445c1e0205d4dc1107800f2046348441e1e000558221e00010286a6
  | 6, 0, 10 => 0x78780004129a9822160f0000825608b343c00020a58000f00010de6a5000442c00021bd500110787800046001a41e1e340114220f0f0102ec860887800681901181ecd0f000086a6000441e30000254221666878000460883cca000205d8220f78878000460883c3c000487d8221e0002808096
  | 6, 0, 11 => 0x441e003c8954000f1800800045000441e000218d400160f000086a5400444c1e000118221e001a008296089781e1e00025822300f000081460883c3c20000118220f0f00008a06000443c00048b14221e000104a296089141e1e0001181e1e001a0086a6000440004378a5422160f000d0046
  | 6, 0, 12 => 0x883c1000020958220f0f08000096000441e8e000114001107878003850883c3c51000118220f0f00210046688441e1e000958220f0f000086a60883c3c040bbb18220f0f00009076348441e1e0205d8dc1107800086f608a301e1e0205d8001e00010526a5000441e1e0205d500110787800096
  | 6, 0, 13 => 0x883c3c00049a98000f04000086a5000442c080001140011001e408145400441e300001180011078004a645000441e1e0485d422be07878000460883c0079020258220f001e4084d6088780004269198dc0f0f000086a60883c100034011822d40787800256089781e30000119f6112487800046
  | 6, 0, 14 => 0x443c000502540011078c008175000441e00129bd4220f0f000566a60883c3c51021358220f0f000085060883ca28b000118220f3a800080960883d9a1e000958220f0f00212046000441000020a54221e00028081760883c3ced0205d8220f0f144000960883c3c51001358d2110f00014046
  | 6, 0, 15 => 0x441e10000114220f3b800084d60883c3c00022218001107994081750883c3c00021d98000f0f0004a6a57d83c3c00021a9800110b078002557d8442c1e000118220f32878000460883c6051000119000f0f000080960883c6000021a98220f0f002140460883c3c00340958dc110782000046
  | 6, 1, 0 => 0x348441e003c8118228c07800f20460887800040a095800111800014045400441e1e0205d8001100010286f5000448a1e00011422be078c0000463d0441e1e00011822cd0f000081460883c0004049bd8220f000109a6f6000443c00128a55f6110f00008296089781e1e0205d8220f1807800096
  | 6, 1, 1 => 0x88780004268a58001e00010286a50883e161e000118001107800e2045688441e1e0001181e3001078000460883c3c000218d8dc110787800256078780004049a981e1e000109a6a60883c00790205d822160f00008096088583c00021358220f0f1d00004608878006802051822870787800046
  | 6, 1, 2 => 0x883c3c00870118220f4707800046000441e02000114220f0f000087f60883c3c040b9a99f61107878007f6400443c000501181e1e000ac086a6000441e003c825400110780008785000441e750001161a110787800046000441e08000954220f0f2ec002560883c3c00024318221e0001012296
  | 6, 1, 3 => 0x8c3c1e1e000118d21107800086f67d8441e1e000958228c07800086f6000443c0a0205d40011079dc00045000441000020514001107878a24d5000441e1e00141422d40787800096000441e75000254220f04000080960883c1000021358220f47000086a60883c3c00020198220f0f14408176
  | 6, 1, 4 => 0x348442c1e000119180f0f000086a60883d9a1e000258000f0f000086a5088343c00020958220f1807808176088341e1e000958220f0f00012066002001e1e000254220f180000863608878a20005011822f907878000460883c3c00340118220f000102e6f608878000a021a98220f0f00008256
  | 6, 1, 5 => 0x887800040b8a58220f0f000d00960883cca1e0205d9001107800f20460883c3c00048958220f0f0009a256348443c00020a581e1e000102e6a6000441e00049bd422160f00008176730441e1e00011822d4078c00004608a981e1e00011823100787800046089781e003c8118d20f0f000086a6
  | 6, 1, 6 => 0x441e790205d4220f0f2ec00046089143c00021a9800110f000122950883d9a3000011822300f000140460003c3c00049a9400110b078000950883c0068188118222e078780004600044603c000116221107878000460883c3c0002175800110786800045000443c000a0955f6110f00008146
  | 6, 1, 7 => 0x898441e1e000118001107800086b50883ca2003c8118001107878007f55a8441e1e000118220f0f000e20460883c6000340118220f04000081760883c0079021a98000f0f000566a5088780004048518221e00010284d60883c6000020958d211078200004608a301e08000118220f0f00009126
  | 6, 1, 8 => 0x446000020a54001107820000950883c041e00011822d407878081760883c3c00023819cc11078c000046000441e1e000194220f0f00009146348441e70000118220f8107800256370441e85000118225e07800086f60883cea1e000118000f18000086a5000442c30000114dc110787800096
  | 6, 1, 9 => 0x1001107800086f6
  | 7, 0, 0 => 0x883c3c51000118220f0f000086a6000441e1e0205d500110787800046089781e1e0001180011078c000045000441e1e000254220f0f00008176348441e1e000118228c0787800046000441e1e00011400110f000081450883c3c00020258220f0f000084d6000441e1e000955f6110787800046
  | 7, 0, 1 => 0x110782000045370441e1e00011800110f000082950003c3c00021a9400110b078000450883c3c00340118220f0f00008256000441e00021bd4220f668780004608b501e1e000118001107800f20450883c601e00011800110f00014045
  | 8, 0, 0 => 0x110787800045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x341b776cd06dddb341b776f2f9b736341b776f2f92224341b7724d6edddb
  | 0, 1 => 0xfe03fe000790036fe1bff272f92224cbc48890d00dd80cbe488930702020
  | 0, 2 => 0xca448893f802200cbe6dcdb280b700fe03fe032802200fffc88932f9ff7e
  | 0, 3 => 0x1a00003070f87801a2544806e005bc1c2c0c32f9b736ca02dc032f12224
  | 0, 4 => 0xfe03fc03f80b70034192327070b030ffffffff2f0b73000000003fffffff
  | 0, 5 => 0x1fc0093f91ffa4ca03fc032802200cbe7fffff86ffdb01fc01ff070b030
  | 0, 6 => 0x1a2544b070202001a00000d06951234192324d000000018000032f9ff7e
  | 0, 7 => 0x37403280220001e40093280ff0001e401f8d06dddbfe1bff6f2f9b724
  | 0, 8 => 0xfe03fe000009500fe03ff6f280fa00f403f603f912224c1e08083078b532
  | 0, 9 => 0xfe188803fffb7b701a2544bf80ff80fe1ade07f80ff80fe03e803280ff48
  | 0, 10 => 0x3291fffffe5c88932f92224ca03ff6f2f96aedfffffffcd060000
  | 0, 11 => 0x35b80003ff9ffb6c1e2d4c80790024fe03fe03f86ff81cbe6c8d3f976aed
  | 0, 12 => 0xfe03fe032f9ffffcbc7e9f0000484834180207280b700fe008803f91ffa4
  | 0, 13 => 0x3e3c1e1ffffffa4c1c3e1e3f91ffa43438160c000dddbfffffffcd6e0000
  | 0, 14 => 0xc1e3f5eb291ffffcbe7e9f3fff2224341922032f9ffff01a3756b070f878
  | 0, 15 => 0xcbe6c8d00680012cbe6dcd8060d858c1c7e1f3fffb73601836160f8f0204
  | 1, 0 => 0xffc08883f86ff80c1c3e083000f848fffc8a97f86ffc93e3c1e1ffffb736
  | 1, 1 => 0xca03fe03070fdfbc1c3e1e3feeffdbc1c3e1e32f922243419236c0009512
  | 1, 2 => 0xfe4488900000000c1c3e1e0060dddbfffc889007f0036cbe6dedf060f858
  | 1, 3 => 0x1fc01fcd0600000183776ff80ffdb00036163280b71201b800032f1fa7c
  | 1, 4 => 0xc1c3f5ebfee2200fffc8893070fdfb340376032f9ff7e35bb776c000dddb
  | 1, 5 => 0xc1c08080f8702853e3c1e132f9ff7e00000000d06ddc9c1e3e1e3f80ffc9
  | 1, 6 => 0x37568000dddbfffc8893fff2224fe03fe4bf80ff80cbe7fdf0d00dddb
  | 1, 7 => 0x3403776fff9fffecbc7e9f3ff9ffa435bb776cd0648c9fe07fe132f9ff7e
  | 1, 8 => 0xca46dc932f9b736cbe6dcdbf802200ca46dc90d6e951201fc01f0d060081
  | 1, 9 => 0x12327f866ac9f5fbf7ef2f1ffff3e3c1e1cd00dd80341802072912224
  | 1, 10 => 0x1fc01fffffb73600000003ff0fff8341923272f9ff24fffdabb7079f87e
  | 1, 11 => 0xc1c3e3e7ff9ffa4fe03fe0f2f8ff7afe5c8a94d0e0000ca02c803fffb736
  | 1, 12 => 0xffe48893fffff7efffffffc060d8580003776c07e007b3418160ff976aed
  | 1, 13 => 0xfe47fffc0004848cbe6dcdb2912224cbe6ddff0706868fe01aa00d064848
  | 1, 14 => 0x3419372ff97ffedcba3fd68f8e0783cbe7e9f0068d858f5f88083280b700
  | 1, 15 => 0xffffffff070f87bc003f4032f9b734ffffe9f0f8f0706ffe48890d0648c9
  | 2, 0 => 0x160c00f000700180127ffefffbffbbfe03d76f8f9fffffffc0110024
  | 2, 1 => 0xfffffffcd60ddd8fffffed82810204f5fbe1e0d68dd9235bb7600d6ed858
  | 2, 2 => 0x32e8b712fffffffc000005bfffffff3fe8ff92
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb9b311019b77bffb9231002648b736060ceeffe7cc440ffff3326e6cc440
  | 0, 1 => 0xff23fe000000036ffffff26e6cc440e7dfeffee48c40099221003874c040
  | 0, 2 => 0x464ceefffc8c40099221002648b700ff231003e48c400ffff1102e6cf776
  | 0, 3 => 0x99221003874f878df6e32240240040a193c1c3e7cf776f923dc039f7c040
  | 0, 4 => 0xff23fc03fc8f70066dd2327874c040f9f31102648b73099221002e6cc440
  | 0, 5 => 0xdc0103fdbffbfb923dc0264884009922fefffcbffbf00dc01ff874f070
  | 0, 6 => 0xb9b31103874f878b9b311019b77376060c2226e48c400a1930103e7cff7e
  | 0, 7 => 0xb9231002e48c40000000003e48ff0000d001f91933bbffffffffe648b700
  | 0, 8 => 0xf92310026488400ff23feffe48fc00f923f003fdbc400f9f31103e7cc440
  | 0, 9 => 0xffff1102648b73699221002e48f7009f2ede06e48c400ff23f003e7cff48
  | 0, 10 => 0xb92310011930000ffff1103fffc4409922fefe6488c89b9b3ddd99b74040
  | 0, 11 => 0xb9b3fffffc8ffb69922d0c00340040f923fc03fcbff81f9f3d1c08247376
  | 0, 12 => 0xff6ffe27e7cffffe7dfeffd8344848060c02066488400ff23fe03fc8ffb6
  | 0, 13 => 0x1e2c1e1ffffffc0e1d3effffdbff80182010000003bbfffff1102e6cc440
  | 0, 14 => 0xf9f3f1e11933bbff9f3f1e2e6cc44066dd2302648b736b9b31103874c040
  | 0, 15 => 0x9922d0c000000009922dc03874c848e1dfe1fffffc440a193010078b0400
  | 1, 0 => 0xfff31103fffffc0e1d3e103874f848ffff1307fecffc018201c1bffff776
  | 1, 1 => 0x9922fe03874fbffa1930103fecffc0a193c1c2648b73666dd23fc0003336
  | 1, 2 => 0xff6ffefd8344040e7dfe3e6864c040f9f3110003700769922dedf864f840
  | 1, 3 => 0x9001d81830000a193effffc8ff8060d1e1e2648b736009001039f7f878
  | 1, 4 => 0xe1d3edfbfecc440ffff3327874f878ff233203fffffffb9b3fffc0000000
  | 1, 5 => 0xa193010018303871e2c1e03e7cfc780000eefee6cc440f9f3f1e3fc8ff89
  | 1, 6 => 0xecf80003336fffffffffecc440ff23fedbfc8ffbff9f3fde2e48ffbf
  | 1, 7 => 0xb9231003ffcfffee1d3edfbfc8ff80ffff33248244040ff2ffe1fe7cc440
  | 1, 8 => 0x9922dcda648bfbf9922d0c2e48c400df6efefee6cc44000dc01e00000000
  | 1, 9 => 0x2227fffccc9f9f3f1e39f7fbff1e2c1002e48ff80464c22251930000
  | 1, 10 => 0xdc0102e6cf776464c2227ffcfff866ddefffe7cff40ffff3327874f87e
  | 1, 11 => 0xe1d3e3e7ffcffc0ff23fe1fe7cff78464ceefc60804009922d0027cbb736
  | 1, 12 => 0xfff31103fffff7ef9f3fdfa864f878464ceefc0340078060c0e1d9b77bff
  | 1, 13 => 0xff6ffefc8244040df6efefc00033369922dcff874c848ff2332019b74848
  | 1, 14 => 0x66dd2f3fffffffff9b3fd007880780b9b31102e6cc440f9f311037c8bf80
  | 1, 15 => 0xffffdddb874f87ff923f002648b730fffff1e078b0706ff2310019b74040
  | 2, 0 => 0xe1c003000700dc0127ffcfff8ffb3ff039f7f8f9fffff1e0013003f
  | 2, 1 => 0xffb3ffdae6cc440ffffffd81830387f9f3f1e2e48c400b9b31102e6cc440
  | 2, 2 => 0x2648b700ffffff00000003fffffffe3fc8ff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 277 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 277 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 277 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 277 then wireAt i else 0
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
  | 4 => 85
  | 5 => 356
  | 6 => 246
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc763424ec68f0783c5b019c6c34fa868beb1ada5b7df9189b79e30e1b76672c5b5108808b3f8bfa1b13da89aaff8b1bbaa50008aa60cd656a5efe83ea56e5938a4e4f122a2f40495a08b4066985dc51597ac1e04948363c691cd6ce08f22fcb18d091ad78cea540e8ce3921b8bdf39f98a1e985d88f0716c830ce82d81fba1ec7981c306797c4bf7749eaa3473e9e564697b15915a0c672b5835c94c57d695dc553af4e755294e595357c3b64e8e7d21434f940b419a088f3f7c0da43d0df5f63676d8ae362a10362faea7b32e20e7b329718b46294e5eb528f0d5f7253b140d223dadd01a901da51762fdd91264ad4909d902da09c6e2a002fbe53c0100dab0
  | 4, 1 => 0xffc77dbffca2a316f8986302f7eda1fef3a81ee9f2cbe779ee8420d1ec2d3376ec2b130feb83697ceb14b874e79678c1e3366075e22b6959e18b7ed5dfe555d3dbf6001dd81b1937d6dbcea0d3e2a4edcc44697b
  | 5, 0 => 0x2cafe03a2ca310122c55d0132be83d992be5549229af0cc5282fbf58275927f626d517cc26c999f724e59174246b0ba3244582e72318092d2261619321e0948021cebffc208ece93200278a21f65f6131e8492181e2cc11c1e0a5f821b8af34b1b531c351a720e0c1a0045bf19a50bc119a17946199b9458195d92b81949a84a1900d97d18f86fa418745f7a171b592b165fe77315bd458214d6339414b43bdc13e5835a1393384d128c28a710e3b3d20f49110e0e02e0420cf639770cf263e30cbc667e0c6aef6e0c678d7c0c5bfe770c009b000b9f8d6d09d10638095ff27b07fef0c8075c8d30073e684b04d83d20047cd9a9039ab99402c864d200f83cf2
  | 5, 1 => 0x611226aa610028c560df8e6f5f5c8e0f5e81c4ba5e3e476a5d291be35c77a6c15b081aa85a21ac6e58fb8eb358a3bdb758771c2f5802747a57d695dc57be753e55c943a654db774d54070b6752dcaa4c51757f4a507cc731506e7f2e4ec863914d79931c4d09940e4cf185b04c067c424bfc22cd4bfae01b4bbc8d834b5ab06d4a24966349b63bc44888e7db47199041463cb7eb45bf42a24598dff843d6ef1640e0f7a040ad272b403f7ac24026a11a3ff6bc6b3eab37e83e9166553cc7a0e73b576e793a55f5613a4b1f9c3876355838250ba937aae1db36c3995133df00383343e47c32c7c90930f2740130a1b3ac2fbfb5e12fb4f0752eef86e52cde324f
  | 5, 2 => 0x8f4f92ca8e4cd8c98df5825c8dc9fe8e8d56c5b38cac1af08c0fe4ea8b778fc189e785088814691d86f6fda285e6119d852d26b88471ff2083ea0f2483ab68de82a7e6168276a940823f9d0e82249cdf8213e4d08212059280864a6d7ff40aa77ef8698d7e3d8c807ce331f27c9e77be7c1ba1ea7a9851417923caef7738891875547240751ab66774b2041f740a118873dd32db73d457bc7357f0e97221de76713bdcdb7026a4b6702338796ea5dcb96e57cb076e3dbf6c6ce020e06b5d8e756a11d46469359069683ddc4b6828b0e86813567f66b9fe15661f2d9065f26c4365cb7653657c7a89656f6cca64d5781d64964bf46345aa0562a609106115fdcc
  | 5, 3 => 0xbd4c0d55bd1ea264bc8cd310ba68ebcbb9f448fab99f9e9cb99cb93cb9844959b970fc94b92c8e2ab76672c5b6929e85b625d094b4b599a4b3f941efb3e08c40b142b7c2aeeb5503aec4eea5ae94b5a1ae73dcb9ad7aaabdab8006afab10a2eeaa3fc014a97fc1d0a930f263a88b0df0a875e28da835d8cba7412d4ea72ee3c1a6a9ff26a69047f1a674ab1fa603a9c2a352bff9a3190919a21d41f1a13af3a6a0b02b82a05cd73f9cc5f8c49c8067df9c3d6f5a9c2ab6e09c2876279bcd12b09a5dd60899f1860c98fa57c198adc64f969565379561d875954fc74a9528a8f29504ed7594ea2198946490149422b51d93c45f8992936d9490efaefe90a7215b
  | 5, 4 => 0xe887bb62e7d61c69e7b08ef1e77b025fe7777d8ae667e541e589afd8e55cee25e4c0f6f8e31a21ebe2acd566e261e47fe0c3a440e0a44089e065b1c0df1ef53cddfd62dfddb8521add229a27db27281dda453195d97809b0d975ad84d929b1b7d91a4a0dd9106113d72ad9cfd6e37f8bd6dbcea0d58c1caed517f164d4b22d23d46fe6c2d24569e3d204f96ecf9af9b4cec1e1d5ce853c34ce512dc7ce09d823cdf95ccbcdbdb488cd8c0102cd625111ccd26376cc17fcf3cb525bc8ca377270c842ad08c7eb3e68c6b73912c605352fc4efad0fc43d75d9c16dfa3dc13f19d5c0d37c12c0b04f81c07b9e0cc0734fb0c040b5d5bf5a5d07bf29f985bead0d9e
  | 5, 5 => 0xfeb47274fe0a371cfdae0f0efd993efafc8a108efb1a731bfa594b41fa0b22b5f95958b3f8e6ede5f8caf63cf8578e8cf7a27545f79dbb1df57e7fabf4a9f5c1f494ca5ef452ddd7f369625ff2e6fb38f1b5a59df16e57f7f09ccd2fefa84915ef72843cef3886a8ef27787aeeaa9ce0ece6a29cec9100aaec8b3f25ec5e1b31eb8d48c3eb28e89aeac7fd8deac7447f
  | 6, 0 => 0x460f770545dc8d81443e8d7142be05b740f974af3fd7d3593eeadb903e90d48d3e8c3cb13d9e1e723c08d0233bb9ee623b576e793b28c1d23ac796933aad94143988c0993752c90a37397a4e3645a9003321440530d6ffe2303e70de2f9f757d2f3d66202da2ccb42ce461a12ca0dbd52c66de412ba0e59d2538f3fb246b0ba322bc7a4a2261619321c3601121b62162208ece931db20a241bd883b61bb76bd81b5235001a50f1c019868dab1925c12418745f7a16b4c83a166f1c2e13e9001e137fdc2e0ffda3820f1d1a690cf263e30c5a57210bf0396e0bca58cb0b6c025409c790d60983cf42058847cc05616d1d04e4780403efbb6501e5f7400094caed
  | 6, 1 => 0x8aafbc5e8a37eba78a2872cb8a25308789dc88308942a4f9881295be870a39e1855cdd6b80538a1c7fec20777f380d357ed96e567dd631057b86ccb67b34c34d7b2bc0d6794e7baa78fd1a2078f553a778f318337855a138773b9654759fbe6d71f6c46271a72261708ba2836e3dbf6c6d13ab906cee0d7a6ccdcd166bf371d96a6fe8176a6cebe967219c7066b9fe1565eba277657c7a896199633c604660c65f507eba5f4d2f345ec168625ebc72fa5e62c9835b9f66a55a6d65e859572a74578aea255752861456bc4dd355d9e04755c9319b5572923953e31fd350ae33c7506e7f2e5014fdb04ec863914cf6d8ee4c7768a74c178a7049ad0c0e463cb7eb
  | 6, 2 => 0xca29b9d5c96dc6d1c9369d9dc8bf2553c8a5e75ac76efaa5c6b73912c6644f4ec6174aa0c5ac41f6c4efad0fc28be1d3c13f19d5bd1a7810bcaa8a54bb9bf1d4b9c6c625b9942c85b942854cb8b5244fb84d2da0b751b9acb6522288b61f06c8b3d0407bb13bedf6af1dd9bcaeeb5503aecc753fae962dd4ae94b5a1ac6dc0fdab477426ab087c5aaa0e7879a9b31502a892be35a7be4e76a568b28ba3a686d7a2db35a4a23286429f60e1949d0893a99bc5e50599c77b55991074b098cbe07998c5d9dc983672419812195e961663409504ed7594d83cf58f6d2d8d8ebfa1028eb098a68e7b60388dc9fe8e8db76d598d9cd6c78bf6bb2a8bed52b38b90cdba
  | 6, 3 => 0xff8aa1b4fe6d716efe0a371cfd476d16fae0e8cefaa79ad1fa7a64eefa0b22b5f69f542df5aa73b3f5a92930f3adac55f1ebed43f0960363ef3886a8ee38751aec8120f5ec224d2aec19ac9ceaf55d81e990f4f1e9475e4de90d2a6fe8457dafe36264dde35cd0e7e34654cee2eab4bee2354b11e14790c3dfe511e1deaec489de5a4849ddfd62dfdb51547ddb303c9fd9cbabb7d91a4a0dd628af5ad42991b3d204f96ecfc0bdb8cf0cd2a7cef53eedcec1e1d5cd6708c2cd4891fbcd0041b4cb56f506cb1ed0afcb17515ecac8314dcaa52767ca851d4c
  | 7, 0 => 0xec19ac9ce2354b11db303c9fa7be4e76a2db35a4578aea252c66de410bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x320404000210000018400000000000200400000a10100000004000a10000018404000e10000320400000e1010020440700c82015130080200c0200c003880310c0200c13008030080200c002880320c0200c021080214c02000030040048c0200c83008070006200843008034081201c000880240c0200
  | 1 => 0x481010021040000841010000840400c0101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2cc28518b08b0ca1421090851481051431c61421010c2040
  | 4, 1 => 0x60020c114e18c08008708b0832841cc2c234a345086285
  | 4, 2 => 0x218d11208518205114540030a28f1cc
  | 5, 0 => 0x79c65464765e1d95d875c7196c76965476581c75d65541d3
  | 5, 1 => 0x8131d46d480781c81c7076475d98215d85a18181d65dc7d5
  | 5, 2 => 0x79970665e89b65d4c71e274772389e4cb0994ca79976181f
  | 5, 3 => 0x8597206991e071a5db5e11c786275c76371c5d670778715b
  | 5, 4 => 0x5c768581c54c65d50271c5947141c775c1e381969478f657
  | 5, 5 => 0x74765959959e1c709f4e36591dc8200a38937e264751f794
  | 5, 6 => 0x71c9178591e361a59986059572079365985f1c7722559847
  | 5, 7 => 0x1dc0876df5d77a31d460769c55c7596538546606471e1747
  | 5, 8 => 0x7d86537165c78d67151d71cd78765964509c7e371d645014
  | 5, 9 => 0x6475200d38131dc86365981c65e1db1e05076628531c4820
  | 5, 10 => 0x71c65c51a4dc71c70739e65f4d86e075c1db5a25607874e1
  | 5, 11 => 0x15c4c7
  | 6, 0 => 0x5d985c65975d88765965c88771965965c71f65b71c6594e3
  | 6, 1 => 0x75465951c71c8e065971a1d965c71a71971c66365d71c71c
  | 6, 2 => 0x71965c81970765c7198df65b65c7dc89971c71c71c75c719
  | 6, 3 => 0x71665c55565965471c8d871765665c5594da85c71c85d719
  | 6, 4 => 0x7195958597966597196591dc59c5df1d965865965c71c659
  | 6, 5 => 0x55c6d979365971965371c71961971c6d97a06604dc718661
  | 6, 6 => 0x6d75dc71965971965971c65979c65e614719659722659656
  | 6, 7 => 0x71c71971c1dc79c51c66071971971a1d9
  | 7, 0 => 0x1c65c65965c71c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 176 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 (range_split z4_96 z4_112)) (range_split z4_128 (range_split z4_144 z4_160))))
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
private theorem z5_896 : ∀ i, 896 ≤ i → i < 901 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 896 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 901 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)) (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896))))))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 401 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 401 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (17, 1), (33, 1), (6, 4), (20, 4), (7, 5), (21, 5), (37, 5), (6, 38), (17, 16), (18, 16), (20, 16), (20, 52), (22, 54), (33, 32), (34, 32), (34, 38), (37, 36), (39, 38), (49, 48), (50, 48), (50, 54), (53, 52), (55, 54)]
def r1sG : List Nat := [2, 3, 17, 33, 6, 20, 7, 21, 37, 6, 17, 18, 20, 20, 22, 33, 34, 34, 37, 39, 49, 50, 50, 53, 55]
def r2sG : List Nat := [0, 1, 1, 1, 4, 4, 5, 5, 5, 38, 16, 16, 16, 52, 54, 32, 32, 38, 36, 38, 48, 48, 54, 52, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 12
  | 4 => 92
  | 5 => 424
  | 6 => 280
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd70500add1ae37d3c8b81cc6ac2fdadeaa00cc74a7c64098a26f77be92a7a6598d8db6f180bfa568370f17270a261bb2
  | 4, 0 => 0x9cd0285f9bd7508899561d26959b9a8c943a2e3b92c7526c929918768ee365618e21c3b68dd03e1b8990382187e1a6e3830d4adf81fea321817f48538047e6777ec2746c7e96e66a7dc5ab477c76913c79030231789f4a6f77f85ddf75277ecb72a195056fcba87f6f9e9b026cd07a6a6c9890736bd138e66a69b007671840ae6512e72d5e8e4eab5c6e97b05c122de257b6cfa64fdc4a864eaf7ba94dcbe48e4af429a64590ff1b43b207cf40ee9fae370f172736ce4deb2e8114232dc3c6582762910d24eecdf5228462672220aaa521b3029a1b7a33981ac2b50419360716193279dd17b2109f0cb0c22808f98de00688f54b05b02c6c049bc82d006c016d
  | 4, 1 => 0xfe242c6dece6d299e9f74701e61f9735e06369aeda2f759cd7cd233fd5889de6d5158634d2ba7a96d0431e22cfcfa996cfbbcf90cef86b8dcb500d0acaec5548ca3de221ca13fe4ec84774abc600d26ebd238313bcbfcb51b923acb2aa4a5770aa03da7fa4597d6aa3f5c5a89f5f1d8a
  | 5, 0 => 0x21a5aa53207c36821fb5d19e1faf63de1ec068cf1e04da0e1de517ae1dc491ca1cb84a031bded5cc1b0ce9d919d498b619a90ab419677958193e6ba918ec5eab1884ecc4186fd35417b9423b16e33fd015f2d63e15efe01315bdd65d156d9845154efe8914d96191143063f312e314db12d7dc4d1274248b12229516119bcd91117b3179115bb97411477f06111779b710f1d9f410e9f47110d7a64f10c64bf210315fc7100a6bf50ff25c810ee080df0ddb20840d95ad780d556aae0cfb3d1f0c8ccfdc0c6141da0c250e9b0b5d0d3908bf6c3e089ae14207f9e79c07a41e3c0606445f049f2a59045dd18f0318e41c01b24c24013c4fe200c79bef0002f4e6
  | 5, 1 => 0x4871bea0471d042346894c2d45d2cd0642f8c74e40a5779b402c938f3fe9447f3fb5d9283f8dbd3e3efefd693e5066413d59920c3ccaadba3cbdb3be3c77f87d3c3a2cc33c3431da3b83628a3b6a6d833b50cf103b0832f03ac9673f3ab1297539f9cea6392fa3ea38f99d6738ec28b137f9aed837bcdb9236e974d234a1523e3475c43c33dede7b31fdc1a431e2a7e72fc3c6682f5ee2712efb9da92e32d1c62d08c75d2b83cc302b722a3e29f2a0742990519b2973cfa128a3bd4528718e1227f7fc64270367e426fc732d26cc8870261b6164250e8fe22400a81123ad25f1238197ef236d2b7b22b25769228be7e62286c967228462672220aaa521cb88a0
  | 5, 2 => 0x7289f8386fe266916d6cc1456c7176086c0331a26bec380f6b4505db6a60696b6a4cb888693ad1dd690f618b68528eba67ba3f0666c0e8bc66ac68c86670fc4b665eae2962761249624d6cbc624a84476213d7b661e849b46197ff34615b8a63615b3f7360f5bed66012bdbf5f05539e5ee665c65ed9c59c5e8e4eab5d420ed95d29b8bb5d10b3f05ce16ea45c22eb665a1dddbb59c78be55878d24c555bc3f3540c4f1f53ff56fd51b62e5a512dba7d5046cf86501d01a5500529ba4fad15044eae918e4e1d4de44e02c5904d851dbd4d4701664d2aa2844ce424174ce2e40a4cb756084c4bbf0e4bb37add4b3602d64af737b1497d59074920379848af5d53
  | 5, 3 => 0x9bb1d3f89ab52a8c9a025641990957ac98634fbf97c97ce997c7f14197b12704976950a69742b348972bc0a89687248796374aec96057ef6957925bf9558d04b952363179521749195156dfd94cf060b943d1703943786db937d1ace9352bb0793518ccc92f7dcd592dda93092cc4ed392ac06a392790bfa92067aca90d7d6ea8eb55a518eb157578dcaa9228da8e2dd8cc44a178ca6ec3b8c980cda8b39d7128a4af6148969aa93857d879883b81b7581c2718481a269b4813bb2267e96e66a7e36a1b87e2ac51f7d849dca7d7b12f77c2e82ec7a7e43917a62361e79ebcb4579c8f46a796d8cd878395f43780dd1417608e36674b90b0774433194736e589d
  | 5, 4 => 0xc22c4a52c2284bf0c1c3a5a5c1a046dbc0912a16bed05ebfbe38ded0bc713771bbc0772cbad3905dba6ccce5ba6b54a7ba5e2504ba296448b9cec9dbb765e785b6f56786b624e0a7b3d85791b13d9509b0e96bdcb0d41b38ae605594addb179bad87596aad18ecbdac816cceab48eaa4ab33ac5aab10cdf1aaaa350ca9fff9b7a9fe287ba9be2e05a8f59d02a8aad732a80eb20ba784fe25a77c527da7515702a73d9b9ea6fe1431a6d2862fa5c4b95ea542467ea52d3158a516b87ca4aac68fa486b7bda47f388da45b29bba42b3efea3f666f3a33a27b2a30e99b0a2d352d4a16e2ca1a15f5e9fa12ce21ea06e1edc9f75db9c9f0460e19d2df7a29c4a5426
  | 5, 5 => 0xe7d28a32e7bf878ae7870ce7e59b5ebbe5812b16e56fd0b9e4113c14e40e927ce36d1a37e2979195e17ca09de1626cf8e0da6ea1e0aee09fe06f08c9e04c8373e013ff4ddff1ffdbdee58403dd2369cfdba86726db91fa07db549db8d8a1bf30d851d1dfd8027459d7d7e807d7b31c47d796431ed754ea54d6f49951d66b34a4d649b313d5f2a7a4d4c76d9cd47d294fd406fb6cd3d2569fd2be4b17d1831203d0fce35bd00141c8cfe84ad8cfd5b3c6cfa1ef83cf589f7aceffbd87cee348a0cc7ec2d7cc38d61ecc1ea279cc0d481ccbad9cc0cb9cd634c9be4d95c92a959fc855ee3fc7aa4916c7034005c6aa8b6fc661065bc6123ee7c4491746c346c10d
  | 5, 6 => 0xff2976fcff24d1c4fe3aea7ffdb82ed2fca1812bfca10f5ffbc0e648fba6b2a3fb955846fabfc7acfaaf1ab3f8aa2cd8f8a9474ef7dcdfa0f75bdc30f73dbe21f7304e2ef6cc4366f6644440f638b63ef524c182f4e43a9bf369ed96f2c8f3f0f1b78194f18ba9c2efe8aec6eec746bdee04029eede7f070ed1a20deec37944aea623ca5e9e6352ee8ff4a37e8cf4a6be8a3bc69e89fb96fe864b10ae7ecbdd7
  | 6, 0 => 0x3c111c863afeb71c39f23b4436a95e2935c30c2e355327d8331fa08630d5817d2f7892332de1b1662d32edb22d0dfcc72b43d1ba2afc17e62afb0b6d2aa13bac2973cfa128b2eab9284bd6bb27c6ef9a27b801ee272081ff26fc732d26f894a925cd91e925afe3222573a1f8236d2b7b23419d79221606b121ce839f2182bb76216887d121572d741f8a439c1e286fb218a5906f186a9eb3183709d6180b7bd4166b17e31617511115f3423f15f2d63e15704800156d984514a6b23413d1ffbe13c0a56113a671bc11cc40551085cab80fe011240a5e13fe066ea6de04e9a55003de45710322b61c02faf5b5024a52df0211824901e5f44700d1709f00804d26
  | 6, 1 => 0x72c2b7ec6fe266916fbbb0286ed249926cf22bba6c5436476beba3996b70d9b56b56a6106b4505db6a627947699422da69590798692d799668111a2b66643a2463f25c0d63cc237f63502a1163069edd60769a71602887c15ed935a35c4907235acf0d6c5a3bd4ed59a155e65996289b58c6eea057adc6a056baafed568436f9567cb6dc566a03545658a8f75602cd0455bbd1f455bb13305500433353a251f45276fd384f577b814f3d47dc4f2bed7f4eae918e4e2c26c54e0098c34dd5ab3149a9e390479e5ac5477f15a444f99c16416dcc4a40c6c3393f65ad7e3f1df3553f020b743e9797923e5066413d22f5d73cfb43bc3cf767d53c7becc63c505ec4
  | 6, 2 => 0xa516b87ca4c44fb6a2103d09a0dd3c66a0b1ae649e3895129ceb4dcc9c4a54269b872640990c6155976950a69661eed3963660d19519b0739379e38693679564928fca0c927f06f491f62c1391e8c0fb91900c659153fa178f1cbef18f028b4c8ef130ef8cef5f288b41233887e8588e87ac8133871c65e6856379f18544b8f784f7d11f84d010b882112b2682092a6e8202ddc9811e803b8118f01380acfaac8092c70780816caa807acd3e7e36a1b87dc654b37d9ac6b17d4fb6c17cb261947c89c1b179ebcb4579d197a079c03d43792c266a78d9ffb078d1490b783eeb3e7824b79976ef8fab7625fa8874e14ff774c71c5274b5c1f57468deda737c8a95
  | 6, 3 => 0xece08e9decb5009beaa6bd03e9b0a380e9a5e9c5e79dcaf9e55b1352e52f8550e4ebcdb9e4899326e2ec55e1e2d729e9dfe6ef12df866f60de1e2226d891550bd887ca38d619cee1d3e29ccbd3806238d3461684d33328e8d32be2dfd31a8882cf589f7acf4fe8d5ce7d3e72cdabbf73cc0d481cca4e242cca141635c8f7905cc5095a34c1bbf05bc16b656ac120ea1dc0f55c1bc0ddadeac0aa4293bfd8abbdbf6f1de2be98f3a0be4f6e8cbde63789bde0be25bc67f6b4bc5f6c20bc45387bb9c2216cb7170daeb4d44326b437223bb1452999aff00714afbb20acacc825b8ac3a71beabf10b2eab33ac5aaa84bb06a622e161a60ddcc0a542467ea52812d9
  | 6, 4 => 0xff936efeff793b59ff67e0fcff3c613efe7d36c9fc6a46dffc6186b5fc39995ffaaf1ab3fa7716b0fa5cabccfa111822f8c743faf7570b67f6644440f638b63ef21919c1f193dbc8f0ed9ce9f0447a19edb8bde4eda90527ed43ddedecf79b0d
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1d0a1e235bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d182092a6e78d9ffb067d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d623419d7911927a610322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55005500550055a000a000a000a0fe00cc00fe00ccfa00fa00000000aa00aa00aa00aafc00fc00fc00ccf000f000000000aa00aa00aa0000
  | 0, 1 => 0xaa00aa0000000055005500000000fa00fa00fa0000cc00cc00cc00ccaa00aa00ff00ff05000500ff00fffe00fe00fe00cc01003300010033
  | 0, 2 => 0xfa00c800fa00c8ee00ee00ee00ee05000500050005fa00f000fa0000ff00ff00000000fa00fa00fa00aafa00fa00fa00fa00000000ff00ff
  | 0, 3 => 0xfa000000fa0000ff00ff00ff0000ff00cc00ff00ccfc00fc00fc00fcff00ff00aa0088f000c000f000c0ee00ee00ee00ccf000f000f00000
  | 0, 4 => 0xf000f000f000f050005000500050fa00fa00fa00c8ff00ff00aa00aa33003300330033ee00cc00ee00ccaa00aa00aa00a0ff00ff00aa0000
  | 0, 5 => 0x50005000500fff000f000f000a0ff00ff00ff00ccaa00aa00aa0088ff000000ff0000f000f0000f000fff000000fa0000fe00fe00cc00cc
  | 0, 6 => 0xa500a500a500a505003700050037ff00ff00fa0000f000f000f000c0fa00ea00fa00eaaa008800aa00880f000f00f000f00f000f000f000f
  | 0, 7 => 0xee00ee00cc00cc550055005500ffaa00aa00550055fe00fe00fe00feaa00aa00fa00faaf00af00af00af0f000f000f00fffe000000fe0000
  | 0, 8 => 0x11001100330033ff00ff00f000f0c000c000f000f000000000000033ff00f000ff00000000ff000000ffff00aa00000000ff00ee00ff00cc
  | 0, 9 => 0xff00f000ff00c0f000f000f000ff000000000000fffa00fa00fa00f00f000f00ff00ff0a000a000a000afc00fc00cc00ccff000f00ff0000
  | 0, 10 => 0xff000500ff0005ff00ff00cc00cc0f000f000f000000000000fa00fafa00fa00f000f0f000f000fa00fa00003300000033ff00ff00ff00aa
  | 0, 11 => 0xff00fa00ff0000ff00fa00000000fe00fe00000000000055000000ff00000000ff0000ff00ff00050005fc00fc000000000f000c000f000c
  | 0, 12 => 0xff00ee00ff0000aa00aa00aa00ffff00cc000000000000fa000000faff00ff00fc00fcff00aa00ff0000ff00ee0000000011001100110011
  | 0, 13 => 0xaa000000ff0000cc00cc00ff00ccf000f000ff00ffff00fc00ff00cc00000000f000f0ff00ff000f000f0f000f00000000ff00f000ff00f0
  | 0, 14 => 0xf003f000f003f03000300330033f000f000a000a0ff005500ff0000af00af000f000f00000f000000ff0000000055005500000000ff00cc
  | 0, 15 => 0xee00ee00000000f000f000c000c0050005000f000f5500550055000003000300030003ff00fc00ff0000ec00ec00ec00eccc00cc00cc00ff
  | 1, 0 => 0xfa00fa00aa00aa000000000f000f00000000aa00aafc00cc00fc00ccf000e000f000e0f000f300f000f3ff00ff00a000a0ff00ee00ff00ee
  | 1, 1 => 0xaa00aa000a000aff00ff00000033ff00f000000000ff00fc00ff00fcf0000000ff0000ff00ff00fa00facc000000ff0000ff00ff00ff00f0
  | 1, 2 => 0xcf00cf00cf00cfff000f00ff000fff000000ff00ffff00aa00ff00aaff00ff00ee00eecc00cc00ff00fff000a000f000a0fa00f800fa00f8
  | 1, 3 => 0xe000e000e000e0ff00a000ff00a000000f0000000f0000550000005500000000330033ff00fa00ff00fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5010f305040f30d0c0e30d0c0b305030a30901033090403304030830504073050406305040330201003
  | 4, 0, 0 => 0x5110403420180c03413170c034130d0c034041f0c0641e02010341d1c040341305110f41b1a0c03413181900418010c00413171603413050315413140c03413120c004051103104
  | 4, 0, 1 => 0x13050403413180c00429040c03428041f034130527074131d1626405040c03413250c0341f0c030a4240d0c034041f03234131a22034000504033131c17034041f0c07413180c214
  | 4, 0, 2 => 0x130503304130511034130c032f4132e0c00413170c074130d0c0741f010c0f42d1c01034041f0c0f413180c2c42b2a0c034130517034130927034130d0c064130501034131819034
  | 4, 0, 3 => 0x1e110c0e41305270f4130c0039438040c03435010c034132b0c374130c0336435040c03413340c004130d03234131a1632413330c32405270310424180c0042b0c033141e110c0b4
  | 4, 0, 4 => 0x2b270c3d413022700404170c0340d040c0341318002341d3c0403413051106413021800413170c0f4130d0c0f41e270c3b4131d163a4050427034170c031040d0c0310413340c2c4
  | 4, 0, 5 => 0x131a0c2c4131a0c004130911034133c17034180c0010413110308413090d03420180c004130511074130d0c0040d010c03413180c3e4
  | 5, 0, 0 => 0x13032330425131103234252d132716035131f010c0351e41270c035132b18032351e2427032352b1c040c03513041f0c0352b27010c005132b0218035132b3a03235132b0c071551e270c0b035131d27160651340273f035
  | 5, 0, 1 => 0x132b170c035132b0c3a1551e46010c035132b0d0c0352b032330105130c0726425270323421052b110323105132b0c45035132b330c0351e130c0326513270c03445131f2703235131d2716075132b02270351343180c035
  | 5, 0, 2 => 0x2b27013f0351e270c034b5132b0c3a4a5132b03231551343270c0351e13120c0352b11040c065132b49270352b0c0726105130c3a03425132b270c3b513480c033051311170c03513110d0c035132b2703475131d3c11035
  | 5, 0, 3 => 0x1e04270c0351e13180c005131f0c03305134f270c0352b180c031051e18010c035131d27163251e270c030e52d13180c03513270c004d5132b4e0c0351e240c033051e24110c03527010c034d52b0c3a031051e134c0c005
  | 5, 0, 4 => 0x270c03511051e130c035551e27010c0352b270c035452b53040c0352b520c031051f270c03105130c033051513110c03515132b0c033050c0330421052b11040c075110c03421050013170c03400130d0c0345013270c005
  | 5, 0, 5 => 0x131d11160355a2b270c0351e1327190351e59270c035462b0c034b5132b0c03585132b110c2651357110c0352b0c0315105131a0c035152b53010c035132b2827035132b110f2351e13270c005130c0315425562b1c01035
  | 5, 0, 6 => 0x131d170c03513270c035c51340270c035131d1c2707513110c0f4251e132707235131d330c0351e13270c2c52d131c270355a2b0c03155462b040c0351d27160310513270c075b52b1104032351e24270c0f5131d1603305
  | 5, 0, 7 => 0x131d2703605135f110c0355e2b110c035132b0c0f155132b120c0352b5d110c035131d49270351e13110c0652b110c0f105132b1c1a0352b110c030a5462b010c0351e13273f035131f270c0f5132b160c265131d1a16035
  | 5, 0, 8 => 0x2b04270c035131d1c010352d65270c035132b180c00513110c03645132703235b51e24270c0051e130c073051e13110c0752d13340c035632b010c03513622703235041f270c03511040c034252d24270c035612b270c035
  | 5, 0, 9 => 0x2b110c0b10513620c0330513180c03005136c270c035131d0c035851e270c036b56a2b0c0369513681a0c035132b0c035552b040c03155131d27160f51e270c071051e13530c0352b2811040351367270c03513270c664d5
  | 5, 0, 10 => 0x1e270323105131d1c0330513180c034d5131d1c110351e1303233051e13110323513270c0370562270c031051e6a270c035270c036f105276e0c03105130c03305b52b6d0c036b513110c035b50013180c0041e13270c665
  | 5, 0, 11 => 0x5f04270c0351e13180c0352b270c0f7151343270c0752b11010c0f5132b492707513270c034d51e130c3a035131d1c1a03513111f0c065461d010c0351e134c0c035131d0c032651d1c27031052b11040c0f51e130c07265
  | 5, 0, 12 => 0x2b270c071051e130c031551e27750c0351e27010c0752d13270c0751374270c035562b5927035132b0c07305132b0c730351d04270c0351e0c03301051e110c0310513111f0c07513270c037251e270c070e5611d270c035
  | 5, 0, 13 => 0x24270c034d5241d270c0f51e132e0c0356227010c0351327780c035132b0c037751327160351513111f03235132b270c665132b110c3a513434927035132b2703765132b1a0c07513432703235131d270c00500130511034
  | 5, 0, 14 => 0x1e132700235131d273f035130d270c035462b010c075131d3c27035131d277903513430c033051e24180c0351343110c035132b490330513492703425132b49110351e270103235131d270c2c52b0c45031051e13110c0f5
  | 5, 0, 15 => 0x132b1c7e0351e13270c3e5132b0c037d51e13270c7c5131d27037b5137a270c03543270c03105131d110c065132b0c3a0352b492703105132b160c3a51e4927010351305110c0352b270c3b1051317270c0351348270c035
  | 5, 1, 0 => 0x1e010c03305131d110c0751e11010c0352b110c035451329110c0352d130c033052d13110c0351380270c325131a0c03325111f0c031051e65270c0351e20270c0051e13340c0351e11040c035562b277f0351e24270c035
  | 5, 1, 1 => 0x13820c03515132b820c0351d270c07105132b0326235131d530c0352d270c03105131f0c03155132b28110351e81270c0351e130c003051e13110c0051e270c037152b0c03301052b04270c0752b110c03105131d0c07305
  | 5, 1, 2 => 0x2b3c040c03513570c03155131d841a0355a2b110c035132b830c0351357270c0354643010c035462b49010351b1d270c0352b1a0c03105131d1a0c0751e270c00105132b0c031552d131a0c0351e130c03395462b0103235
  | 5, 1, 3 => 0x132b2700235131d0c3a03513270c074d52b270c030a52b010c038652b0c0326105131d0c072652b270c0b85546010c03425132b2e0c035131c2703515130c03264252b04270323513111f0c0f5270c07105b5131d0c03775
  | 5, 1, 4 => 0x132b340c0352b040c0330504270c034252b11040c035136c4927035270c8903105135f270c0355e2b270c03511041f0c035131d180c0351368180c0358813180c0351e13180c075132b270c7c52b87270c0f52b5d270c035
  | 5, 1, 5 => 0x2d13270c005131d0c03155278b0c03105131d820c035132b0c003052d27010c0352b2804270351327180c0051374270c0751d0c033010513270c036451d110c03105242b270f2351e13270c075270323105b58a2b040c035
  | 5, 1, 6 => 0x138c1a0c0351e1c010c0351e6a0c033051338110c035131d830c0351e131803235132b110c0b5132b11062352b270c0010500041f0c0341d1a0c03105132b0c033951e27010c0051e130218035132703234d53513110c035
  | 5, 1, 7 => 0x13273f034258e13270c0352d13270c2c5132b072330513270723425132b11072351e8d270c0351e130d0c035270c03107051e132719005242b0c0f30524270c0f4250c0330105b5110c03105b5134e0c034d51e130227035
  | 5, 1, 8 => 0x1e180c03105130511270355f11040c0352b110c061051e134e0c035132b0c3a075270c03104d52b273f0310513110c064252b270723105132b5303235130c03304d513110c034d5131d110c0f51e134927035132b3f03305
  | 5, 1, 9 => 0x2b110c0710513530c034251e270c03105131f270c0751e13270c215132b110c0e5130c0730425131d340c03513110c074251d11040c0351e130c033051e13110c035132b0c8f305132b0c06155132b180c0751e24270c075
  | 5, 1, 10 => 0x132b07262352b530c031051e131a0c035131d900c03513270c075151e87270c0352b0c0730105270c0742105
  | 6, 0, 0 => 0x132b110c033061311270c034261e13270c030f663132b270c036132b27180c036132b270c3a036132b270c0726613432b270c0362b27010c0310646132b270c036132b27920c03681132b270c036132b270323306132b112703236132b270c03716132b27910c036
  | 6, 0, 1 => 0x1327160c03426132b11160c0360013111f0c035132b270c03156131d270c030661e132b270c0062b270c03301062b11270c031068a132b110c036131d2b270c0761e2b27010c036001343270c03513682b270c07600132b49270352d132b270c03613270c0330426
  | 6, 0, 2 => 0x1e13270c0051e13270c03106132b1c270c0761e13270c03006002b270c0310500131d270c075001e27010c035131d65270c0362b27160c03106002d13270c035131d270c0307600132b0c0330500132b110c03524131d270c03693132b270c036132b160c03306
  | 6, 0, 3 => 0x13952b270c036132b1c010c0366a132b0c033062b270c03106b6131d270c03326132b270c03606501e13270c036132b11270c0f656132b270c07646131d270c0361e13270c034d6132b49270c03600132b1a0c03513802b270c036131d94270c03613682b2703236
  | 6, 0, 4 => 0x138c2b270c036132b970c0330613962b270c036131d2b1a0c0361d2b270c03106682b270c031062d131d270c036138d2b270c0362b1104270c036132b27160c0f600462b010c035131d2b0c0330600132b0c03265131d2b110c03613682b0c0330613682b110c036
  | 6, 0, 5 => 0x132b270c0055613270c0342656132b110c03600131d1a0c035132b270c0310613801d270c0361e1327010c0362b1c270c03106001d270c03105132b1c0c03306131c270c03426132b1c110c036002b04270c03500131d0c0330500131d110c03524132b270c076
  | 6, 0, 6 => 0x242b270c0f513412b270c03600270c03105b524132b2703236132b0c033069650132b270c0361e132b180c036132b270c0b036562b270c03106132b270c034d646132b270c076132b2703062362d5613270c036132b87270c03613942b270c07656132b0c03306
  | 6, 0, 7 => 0x2b6d270c03106001e13180c0352b270c030610646132b270323600132b110c06546132b010c03613942b2703236132b0c030630613270c03064260013270c034d500132b273f035131d270c030f61e13270c033061e1311270c03600132b2707235132b270307236
  | 6, 0, 8 => 0x2b270c030710600132b0c073050013270c0742500132b110c075242b270c03106001e13270c035132b270c030e6132b0c030730613270c03074261e1327160c03613982b110c03624132b0c033062413270c0342624132b110c036138c1d270c036132b270c034b6
  | 6, 0, 9 => 0x462b270c031062b27920c03106942b270c03106132b27010c036132b273f0c036132b3c270c036132b27790c03646132b0c033064613270c0342646132b110c036131d270c03106002b270c0710513942b0c0330613942b110c03600132b530c035132b04270c036
  | 6, 0, 10 => 0x1e131d270c03613111f270c03624132b270c0f61e1368270c036881e13270c03613270c03105b600132b0323305001327032342500132b1103235132b59270c0361e242b270c036132b0c3a03306132b270c03996562b27010c036132b270c03866132b270c037b6
  | 6, 0, 11 => 0x2b110c031051e131c270c036132b0c03304a600130c03304250013110c03425132b271a0c03600132b180c035001e24270c035132b110c031568a132b270c03600132b0c3a035132b270c03306132b11270c036132b270c0351600132b0c07265002b270323105
  | 6, 0, 12 => 0x132b270c039a600131d2716035132b270c036b62b270c0310856462b27010c036132b270c03266132b277f0c036131d27010c036132b270c071061e5613270c03600132b0c03155132b27030f2360013270c03515131d2b2716036002b0c033010500270c0342105
  | 6, 0, 13 => 0x13962b0c03306132b270c039b6132b270323106131d270c03306131d11270c0361e13270c030662b270c030f106131d270c0351656132b271603688132b270c0361e132b270c076952b270c0310600132b110c0f56a132b270c036132b0c030f30613270c030f426
  | 6, 0, 14 => 0x132b27010c0761e4613270c036131d2b1c270361e132b2703236132b0c03301061e1394270c03613270c0342106132b110c03106001e13270c075132b270c070e613622b270c0361e13270c03076002b11040c0351e2413270c036132b27970c036131d271a0c036
  | 6, 0, 15 => 0x132b270c07306132b11270c076139c2b270c03613681d270c0361e2b270c031062d1e13270c0361e132b0c033061e132b110c03600131d1c27035001e132703235132b270c036961e1327180c036132b11270c066001362270c0352b270c0b03106132b27750c036
  | 6, 1, 0 => 0x1e270c03105132b27160c076132b277e0c036132b11040c03613982b270c03624132b270c036001e130c03305001e13110c035134327010c036132b492701036132b6d270c036132b53270c036132b270103236132b27160c06656132b1c270362b27010c030f6
  | 6, 1, 1 => 0x132b010c033061327010c03426132b11010c036132b279d0c036132b3c110c03656242b270c03600132b270c07513652b270c036
  | 7, 0, 0 => 0x132b270c035132b27160c036132b270c03306132b11270c036132b27010c036001e13270c0351e132b270c036132b270c03106132b270c030f6002b270c0310500132b0c033050013270c0342500132b110c03500132b270323546132b270c03613942b270c036
  | 7, 0, 1 => 0x132b270c075132b270c0307624132b270c036132b270c0306656132b270c036132b1c270c03600131d270c035131d2b270c03613682b270c036
  | 8, 0, 0 => 0x132b270c035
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
  | 0, 0 => 0x31bd18e300703f6fdef9c8108ce42e77bdefcf1802019c858c
  | 0, 1 => 0xce408418c000339eb596b4a53ce7fff98dfbdffffffe048108
  | 0, 2 => 0xcc3b7b7ff3f7cc610039c75a4ffc084673d7bb39effc007ef7
  | 0, 3 => 0xc83a527fff6b3f6fdefef7bf3ffc2e7621cbc3ff9fbf8c71a0
  | 0, 4 => 0xc639f8001c8c339effdff85ce4a5ad67ed3b5f390b99ff858c
  | 0, 5 => 0x318529e31c783ffffff9c85cef83e52630341fe0e949ffcb5b
  | 0, 6 => 0xf784e099e2427ffeb598c73f0ce7bff6601318e7e5f0738c0f
  | 0, 7 => 0xffe5ad98de9cf39f673ffffffce7bff7fe373ce71cbff07ca4
  | 0, 8 => 0x1a527ffcfe210e5e0000000fe3ed203e0d6ff90211ffffff
  | 0, 9 => 0xfe3ffa631cfcc0004a79cf7fc39ff7f842103bde96a7f3fcac
  | 0, 10 => 0xf9be52fff2d6ce718180076f6ce79fc631dfd8090211fffdee
  | 0, 11 => 0xfe7ed67f20423ff0210030253003e527fe2427de0200730c07
  | 0, 12 => 0xfffed66721f7ff600000c835afffdfdff3f6b3ff0210003020
  | 0, 13 => 0xc83e525adfbdf18ffefff7ff70039787fe343ce70011fc7ff4
  | 0, 14 => 0x3bc687842d2b3180381f37ca4ffc68780e096c00f462007ef7
  | 0, 15 => 0xffc0846310d40c6180e6378200842067fdf693de97a76b4a53
  | 1, 0 => 0xce42e7000301c00098deb7af3c639f8633cfe3ff0391ffffff
  | 1, 1 => 0xce42877fe0423f80201ff7ff7c03e527ffdffac0f949fffffc
  | 1, 2 => 0xbde72ffcff2bfe0fdeffcfdeeffe7efdadfbdf18e3c19c77f6
  | 1, 3 => 0x31887a1fc7de401c00580c0844006949fcfffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff18800070394c401ce62000000e773988039cc400000000
  | 0, 1 => 0x7ff88039cc4014a4200000eff8c677ff9cc400359dff
  | 0, 2 => 0xe531005290f38633803ce6200fff1007398f3b9cc7fc001dff
  | 0, 3 => 0xe030007fff803f4fc01ce63f0fff1007298802948401ce6200
  | 0, 4 => 0xe731f873988c39cc401ffe3ce5adeffd290800000381ffe200
  | 0, 5 => 0x18cefff398f03fffc00000000f83e00739f83fe0c001ce6200
  | 0, 6 => 0x18cee08d677ffffc401ce6200e531e700000006303e0319c0f
  | 0, 7 => 0xa521007fffffc003863ce63fe0000ff0c6773c633bffc06000
  | 0, 8 => 0x5adefffff8fc29487e00001ffff3f0003e0fffe0c001fa7e00
  | 0, 9 => 0xff3f007398ffc0003ffce63f018ceff800003b9cc401f1fc00
  | 0, 10 => 0xf8fe00fff88006338000001fee731f87398ff80b03ffffffce
  | 0, 11 => 0xff3f007f988039cc4000f83ff000e007fff8079cc400301c00
  | 0, 12 => 0xfd3f0000007fff4c4000e03fefff1f87c1f003f4c400b5bc31
  | 0, 13 => 0xe0052978039cfffffe7e000000f87fff83c630001fe7ff0
  | 0, 14 => 0x1aceff8c677ff9cc781fffe0018ce0780607fc003862001c00
  | 0, 15 => 0xa52100739880063381ffffe0018ce07ff9f8029487814a43ff
  | 1, 0 => 0xe731e7000703c00039dca6200e531e073f8fffffc781fa7fce
  | 1, 1 => 0x77ff8ffffcc401fe7ff0e03e007ff8ffa80b801fffff0
  | 1, 2 => 0xbdef07fc7f03fe0fbfff07dcefff1e75297fff80c381ce63f0
  | 1, 3 => 0x2948781f07dc000c00783e08c4003bfffe7ffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 158 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 158 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 158 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 158 then wireAt i else 0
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
  | 4 => 10
  | 5 => 208
  | 6 => 200
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6b1623fd80274598e33f5dd527e786a44d59c0e28a0979a224e8c5c0867f8080564918801382fdc
  | 5, 0 => 0x5629b3f45613db525602cd0452f252995276fd38518c533e4e2c26c54e0098c34c4409254a254feb49c7bb3149a574a349841e5748458b0145f545e6451f143f4382bbe8418c2a683efc2d6b3e6ac7cf3cfb43bc3b5f2be336050f2a356a32e530d2d2b92e776cc22b66a2db293aa6ba2871ee6927b801ee272081ff2697b06525b22e8925afe322241ad7e823c6cd72238fa3182352f7d623419d792112c2531f8a439c1e2da31e1cdd36261a5b5eb71a46a9e716e67f3e16b8a96e1635af2f16272be6138c478711d274d711927a610fbb1d040fa078d00c8e1e120c685f6a05f74db205af0c7f04ca7f9d03b8717802f6c3d601956e5501774ab90128c9a6
  | 5, 1 => 0xa0dd3c66a0b1ae649d95e4829ceb4dcc9aa61c1999be06a4995b6fcf97a4bf7196f365309685af1d94493f519379e386936795649349bf3692d0157592cde780915f769890c6411790203f518f1cbef18ef130ef8dd2cdbd89cff6c589195c47885206a2864426f982605081821b26c581f9508681cdc2847fa22fb67db52f8a7d4fb6c17b26855a79ed0b5279d197a079c03d4378d9ffb07825724278134b11779a7cf276c309f9756526df74ada41f702866dd6ed937216e71fc026cf22bba6a8e60ae6a62d2ac6a62794769d65b9f68111a2b67e3cb7067ba10b064e6368e63f25c0d63502a115fc4b3415ef74e1c5ce525ee5aedabc05725de19567cb6dc
  | 5, 2 => 0xe857c023e7c12fd5e79e3ee7e793b512e6cba475e63715e3e548b92be4899326e17b0f0ee151129be085f5a2df866f60df20a3d3de650322dcab91a3dc8003a1dbdd0898d9f00b22d9ad7b1ed818a8f8d620cf80d5437f3bd4b5edc8d3ecc7c7d3db6d6ad3ce568bd3cdd285d3b39ee0d3a24483d384820ad2764d4dd213d45ad0a1e235cd770617cb2c43e9cad0e089ca36e163c8b2b799c7be11c7c6f9436bc281578ac1df1102c1b2607ac0e11911be2690aebde0be25b9dbba3bb9b02c39b59fecddb1a0630fb0de8765b0261a32afa604d2af5dab68af4377c3af321d66aa8483f1aa0d13c0a8b3e2a5a5e2e6eba53f032ca52812d9a22b8d0ea119e7a8
  | 5, 3 => 0xfdb93c9ffd2c7446fd00e644fc6186b5fc15c69af96e662cf942d82af784469af682bf22f3261c64f237e8aff20c5aadf03ca66eefd44eebeb51c32ce91e897b
  | 6, 0 => 0x54cfd6d55496adee53f1da2d5322413353083dc55246f9235118d6724e181c254973cb5a47cf14f844a985df446534ef44608fe241189b3a3ed527903d7cca673d08c2323c61b9213c5175ab3c031f573aa3c6ac3993e2b937b848e4378cbae23352dbce32abd2bd3262073831d366d82e91394b2b4844bd2b02e9f02932dee326f831bc2659db2825dd97ca2485f8792352f7d61c0f70781bda94ab1b3fc8261760dd5a1757a8a71641f766153da8bc12c3ee3b12bc9db91249c6e811927a6110aca41e10a4e70110710c500ffabc5e0fa80a5c0ed4e76f0e8112ae0e50dca60b0410e40893e0840728131f046f0bf603f2196303b8edb30354b9ec003c1023
  | 6, 1 => 0x996aad2398e07dbf970843d39553c75a941ee1eb91cd037f91225c2090aa02728ffb421a8fd40b788fa87d768dfb50e08d251d198c5f2bff8c339dfd8bf2a1508baf93348a68fb878a3b6098869f6fdc863cd907861e251485f297128289d7c0802b286e7fb17ead7fa22fb67df95a5e7dac210e7cd87af27be4219c7a847ae57a3741957878b00578135d3c75a9ceb274ada41f744373fa73a322927325903171c560af6f1f8b2c6f149ea96edab9be6ebff4bb6eaf2bbc6e2182756e01e2966de3f2776ddf7d246d263ee76b454bb36adaf0ae68c866b267d0cec2663d22966553873962457c065fd736de5f214d135f12804e57227ddb56438df5551d18f7
  | 6, 2 => 0xf150752eeff69d78ede69525ed041c1eec090fb3ebabc705eb919360eb803903e5da9ff9e540dfade4ecff9ee25e28a0e1cc0034e17b0f0ee114841ce0ba0062df4f67d6dd1e0fa6dbfaeb30db8af949d8f9f269d70844bdd1cd36f1d0a1e235d071de20ceb77230ca21c25cc8be71d0c7af0354c635aae5c5933e73c53e9485c4a0223fc4478df3c1ead472c1d0a0cdc1bf4670c1975700bfb70f65bf98b147bef1a836bc33de1eba2e0454ba154586b14e5d99aeadde77ab525bfcab07f9e6a974081ba96ded2ca912d827a82ef62ba6bd2373a6a2efcea6919571a5e2e6eba3f876e6a3e41fb8a3c9ec13a3b891b6a22b8d0ea13b89999adf2fac997e9dea
  | 6, 3 => 0xff1c5b1cfea998f5fc8c323bfc29f7a8fb295814fab4a6aef950f3edf365db08
  | 7, 0 => 0xf150752eba2e04546e21827544608fe22932dee32659db281249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x314404000a10000120400000610100104404000e10100018400008110000008404000210000210404000a1010030040000000010032040000c910100000008000e100901048074081200c83008000000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x621882210820
  | 5, 0 => 0x29805400a87340701cec581484950521cc029480
  | 5, 1 => 0x39560812517a404800aa690c2294ac281e6291a0
  | 5, 2 => 0x2c8ac280a52800a74105944ae6a0a5290112b409
  | 5, 3 => 0xa38a7321035a0a5821a0320b2895736c0ae94405
  | 5, 4 => 0x4258f4a0a2a15658165161a054495104a6899012
  | 5, 5 => 0x315af280a6016050228e02810601092964a88105
  | 5, 6 => 0x251c5051c52168e681f4
  | 6, 0 => 0xa21e502010298a50000865500401c828008420a0
  | 6, 1 => 0x2a1062910043505418a8001044028e000a802108
  | 6, 2 => 0x14a803cb03a0122c50841505030056150060108
  | 6, 3 => 0x4200521404051d2051c8890a8451c54340f0340f
  | 6, 4 => 0x69a4a8a00801400401104811092a2844951021a0
  | 6, 5 => 0x440a8049512800a000054350041508020a044185
  | 6, 6 => 0x1506414c8
  | 7, 0 => 0x80210840000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 92 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 92 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_416 : ∀ i, 416 ≤ i → i < 424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 416 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 424 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 280 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (17, 1), (33, 1), (10, 8), (11, 9), (25, 9), (41, 9), (11, 43), (17, 16), (18, 16), (25, 24), (26, 24), (25, 57), (27, 59), (33, 32), (34, 32), (35, 43), (41, 40), (42, 40), (41, 43), (41, 57), (42, 43), (49, 48), (50, 48), (49, 57), (51, 59), (58, 56), (58, 59)]
def r1sG : List Nat := [2, 3, 17, 33, 10, 11, 25, 41, 11, 17, 18, 25, 26, 25, 27, 33, 34, 35, 41, 42, 41, 41, 42, 49, 50, 49, 51, 58, 58]
def r2sG : List Nat := [0, 1, 1, 1, 8, 9, 9, 9, 43, 16, 16, 24, 24, 57, 59, 32, 32, 43, 40, 40, 43, 57, 43, 48, 48, 57, 59, 56, 59]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 32
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0dd32ccea9ba96de5ece2a2dd9e4c51d88f1b14d83b7632d5034582c7a7fedac26c050fc1f2c1f0bec13e3da17fc62f95da5ee88823e42e826ea7447cb1d5ec7898e6da7539f7f972b8b35465a672555fa284fe5e0ea6725475dc90518fca9749ce25c83527c71d344e52892f4793971f37eee917bf90de0387678201e47fac
  | 6, 0 => 0xff8168a2ff13f26afe4558e9ebb17d13d55e7994cf7e460ebc5f363eb23cce009374a8b29113e54389a9dbc06ecbae436cb2dc484638bc0343cbfcf3
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f05050f0f0505f0f0f0f0f000f00f000f0000000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a50505050f0f0f0f
  | 0, 1 => 0xf0f0f0f0a0a0a0aa000a000a000a00a0a0a0a0000000000f000f000f000f50505050505050500000000f0f0f0f00a000a000a000af0f0f0f00000000
  | 0, 2 => 0xf0a0f0a0f0a0f0af0f0f0f05050505f050f050f050f0500000000a0a0a0af000f000f0f0f0fa000a0000000000f000f000a000a0000f000f0f0f0f0f
  | 0, 3 => 0x50f050f050f050ff0a0f0a0000000000f000f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2082d72a0931054831356a4105b25412220a90a20a95041060a82096c5790626a90417294820b58a41896a5410414aa0e31054c42882a4188205
  | 5, 0, 1 => 0x2082c52a0820e94991882a8208385412e272a0e312d4931054b620c4154104192a0951055042896a42882d54104e5ad88312d504a896a4188345
  | 6, 0, 0 => 0x1041882c6412e3105808214415320831058082082e50208312d5041882b6010620b55e820c416020820b15041882d6010620a9504194416410620a99041882e6
  | 7, 0, 0 => 0x820c415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4bf2affffe7e30f80101f807e44c3e3cf8752d54ccd6dd7dd9497f77
  | 0, 1 => 0xffff5f700d1a780d6d0110783860fca48a088001fddcd05041dfff8088
  | 0, 2 => 0xf7f7dff7ffe52672fafbe20006b66c3e3ffb80d002030f8d3c0783ff7f
  | 0, 3 => 0x7f2e587fdfd01107838008
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd6ff08ffffe7c3cfcc201fa07e00f3f3cf851490402ce4c3dc98d9eff
  | 0, 1 => 0xffff0f759c98782ce4c200181860f4c6cf0880007bfc000001dfffe100
  | 0, 2 => 0xf3f3cff7ffffc47fffffe200000eef3f3fffd9c98403cfcc3c01819eff
  | 0, 3 => 0x2636787fcfcc2001818000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 34
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe893625f882ea8e25f47c98d4c55550845b931f51afd353c
  | 5, 0 => 0xfeea19d2e6e9e5f1ddc13115d43dba4ad1d52bccc3c83a5dbb78fa15b52a37f8ab56daf5a8ee4c77a576a76fa30e18f19e0a43a498ebb0b3938c1a478f5fb4df88352f6185cca0e37523644f7058be736f4330c9670c46a464a3b826608556705201b8bb4af2a4bb44c40fa4425b812630d8cffe281d70ef220bc5661c2b91e00f0260ba0e9098fe
  | 6, 0 => 0xe4fac21be292339ddf9b2bafdd329d31bc640ccdbb341e12b5f0be62aec74b75a967b5099d544d897d6da2187a230fa478f12a1a771306257407ca1a638b81de5bafac8c3d562263104786800f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200400000210000300400000a1000000000000c010100310404000e1000001840400c810000100404000210100000004000e1011230080320c0200c020080240c0200c1300803000a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa418820
  | 5, 0 => 0x5a94e33673949b18be314c51083dcd6316a4a0e6
  | 5, 1 => 0x1c9
  | 6, 0 => 0xf7bde739ce73bcef7bce73bce7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(17, 1), (33, 1), (20, 4), (21, 5), (37, 5), (25, 9), (41, 9), (28, 12), (29, 13), (45, 13), (17, 16), (20, 16), (20, 52), (25, 24), (28, 24), (25, 57), (28, 60), (29, 61), (33, 32), (37, 36), (41, 40), (41, 57), (45, 44), (45, 61), (49, 48), (49, 57), (53, 52), (53, 61)]
def r1sG : List Nat := [17, 33, 20, 21, 37, 25, 41, 28, 29, 45, 17, 20, 20, 25, 28, 25, 28, 29, 33, 37, 41, 41, 45, 45, 49, 49, 53, 53]
def r2sG : List Nat := [1, 1, 4, 5, 5, 9, 9, 12, 13, 13, 16, 16, 52, 24, 24, 57, 60, 61, 32, 36, 40, 57, 44, 61, 48, 57, 52, 61]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 10
  | 4 => 236
  | 5 => 789
  | 6 => 377
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb4c50aacb1ac845b85466b5af0e00d5a8e5787d780b8e5c7271c6df6513a4675f79dcea4e7cfacc
  | 4, 0 => 0x2d7c843b2d6fc5b82c964c012c0a9b832c0983582b4bc5cb2b05c2f02ae4f2c82ad0e5182aaa02fb280a7a682742299d257cc2b4250fe42b23754b82234a7d4222d6c30e225c022221a581b421196e551fab1dde1fa07da31f66315b1f61c9161f43a7b91e3fb8761bae3e4b1ba069421b4533271a849a4619ba61c7193c78341921fcca1912b18e17854f60170a2218162a45b6121aa418120526bf116316610fded9190f364b620f323efb0ee7e6010dea8e430ddbcd630ca893ae0c604d670c32d7b508d245f30809f52807ecb73e07e11437074f3a3e06d900f206448e3f062a12d504e6144d0412382302120d7700ba82ca00b0c56200428dec001ff7ee
  | 4, 1 => 0x7fa8ff137ef78b907d04efd07cd644777a7b6b66747b8e177367255d73218beb71fecc9c712a565370620588700f2c666f75214f6e9c9e9f6de3f3966dbc31fa6d25b2386c1dacd56a4922f269111be06628690164c3cd5a639b8d3e5fea6f595f9d15005f1e32da5d55bec25d1742715aec95f45a2dc8435795d2e85758563455be36c053307f0c4ff49b9a4e05f0384d48fa2347e4b70a472d346f4713864844f1aebd440017bb4196dd094067afad3fe5f45b3e43afc03da852433cdec7e23c6cad7f3c1677173ad14d933abf79443a51102e3874aca93748c6f534eccd15349d6ba9348e1c5d34877c7c3411584a323cb9cf31c0574d31b444642e66999c
  | 4, 2 => 0xc812d6b1c7bbf2b1c7a46d9bc6108a0ac5de7921c4debf81c388b7c3c04a8e20bf4d2235be33a101b93e2208b8dc7f88b7f342bab611fc4fb2d02021b255bfe9b1fb637eb0d27dd9b0853422ae50b906ab7640a6aa94f2b2a50c44fea4bbcd26a450834ea408320ea31a125aa1d788e4a097f5e9a08e2d64a0545b60a01221fb9ded38709d6110b09d1d9dcf9a963c0799fbf11b98e52c049610beba94c652699397ebac93691742932bad5c92a211a09257c07191c3e331917526ab8e2a971c8d569ae28ceb4e008c3e0c3189cc5459895039c2892c69808849505584fd38b884cffd9984b2d8928480f1008359ef7d819488948169890581445ffa80dbdd8b
  | 4, 3 => 0xfebf32c1feb8db80fbeffc0cfb905f2afa8bb6ccfa0acb20f9686372f8a7b39bf7967815f4961c91f4575049f1c2395df19b8fd7efb5c5adeec6041aed4aa3f7ed280df9ec11e547eb6e4072eb37657feaad2449e98767a4e7cd24d5e5addfd8e4e93055e4611635e3005108e158071ce08fb651e026ede5deca4f68de40b583ddde8691db594da5d876567dd85d053dd83f7b8ad7335955d1692c40d005b9d7cf9e6242cd3951c8cc915f92cc360bfd
  | 5, 0 => 0xf699aad0f48527f0f2f613b0f21bf680f0b55500eaca4980e6cb43e0e47204e0e1f18990db6daf10db01a610daff0450d8c099c0ca893ae0b8311020b72bceb0b48de8b0b44348e0b183ad90b033de40aaaa0a20aa9e3ee0a7d84550a5bfb470a105bd409fda6f409844875096ddf5b08e4909608d82d5508b46d510885dfde083001d507fcdf9a06b409ea067e0ae30655593206448e3f05a5c8cb0543520a051f61800507d24a047c1ab2041f90bc041d69fa03f026fd0361da0602cb506b0283450a0201d7d601b9a23c01a8de360186dbfb0182928b0160805e01499ed000f4937200ea0e2a00e87d7700ddfe2e00beb5f600b386b000b2fe22008b5d72
  | 5, 1 => 0x2a2f97ce29d0e71629b5b8ca28c5a6f52882703a27b6b67e278c13762679dfe82612b94025e2bb072594ed48257cc2b424aa5cf5239f2771232cdc1a22c0355a22bc3e6c22ab0e05228e682e228ca40f2195edcd217ebc012175b346216bbafb21499cec2117028e2114a47f20e112ab2006f9fd1feb32971eb969371ca8e4481c8a48da1a7d00a41a098082194917bb18f97d5d18a15742181c2157179f9de5170ff5791611661a15bd2e7c15b64ad215311b1d14942981147a7c80144b2e1f13d5e82313b69feb13984eae12ded36c12a75a581262976512448c5b121dddb911f3bf431175b3f610f431a210e189c410c8f01410c09fce10542b000fbb749a
  | 5, 2 => 0x439401104356e3c142f8330942d29a8942cd337a4298a263427534584265108f4262bdf44202696241e5fa4841392adb40da7a2340053f933fb019483f96602e3f6d7f3d3f4979303f0db7943e9a939e3e8a06443e39eeec3d06ba2c3c9d8fd83c9befcb3bea28ae3bb0bb333b8b77f63b520a7b3b35c29d3a51102e3a30566539f7f13d39b53519399e787d39994085394b790938f55ff938e83da235b5602534cacfd234bf8011348e1c5d34421b7c3440799832f815e7327d7cbb31f9c4c831e8ee423182bd1b30882915306431562fc4002c2fa0b86e2f7217c02f4207b62f1fdc6f2f1708272de2902e2d75a4bc2c90312a2b547def2ae8076b2ae5b394
  | 5, 3 => 0x5aad4ff15a90a01e59e8965259e07bb959dc2d965948bc2257f6541e5774692f5758fe5557395e095713995d564ecdb65559040f5552437f55521963552e32ba552222a354fa535754f392c754f368ab54cf8202541e66c053bb6ae6533aa95152fa22df52bfd07a52752780526452415241632551b5b13051411f5a4fd2160c4f8e41914e8982934e45750b4e05f0384d6b76254d5cf9de4ca4f9584c87732a4c4d99754beb2c564b1e70404a2bcddd49d6584149ca48454977a789487cce234855afce4843bb2948057f3147f6ff164798b629473a057146ccf020466e4bdb4650d22d4633a80e4616830745fa659d45816c3d44a534b6440487b143be3ddc
  | 5, 4 => 0x708db60770620588705314d17018cce76fc657d06fbeb8c16fb4637b6fb0ef5f6f24dc006e9c9e9f6dad82b86cbdc00c6cbbb0a86c952e536c2f9d496c1ee2d76bf38aa36b755b966b20111f6a00ee9668fb2805684654e367a35195674622a866e771f066ba0f496689feaa6687f66b666fef73665b5e9165bba6b265b42dc3656bdc836422b707640fe06763a8ba70638e80b0635817a3633cbc2661fba05e61a90d03618636ce617230146127861661137f5c60f6a8ee60c210d25fe743c35f5c56885f41c7035f3142055ee3164b5ee13c5a5ece94a35ec4bb255e99a3c15e5df2175d96da945d95cc125d20e2f25cc2323a5c9c4f315bf9e67c5ab598c3
  | 5, 5 => 0x86fe5ffa86361747862c2f6285da192185d830ee85cd7eaa85c02ae0857f596b85100ae984ec623884546dd482d51104826b29b2825ad2b582278ec881ddfa1481bd91ee8194889481697bcd8162d52980aa6489804bb3d18033c36780145ab97fb209967f974b767f81ee867f1fce1d7eeb74987e6d458b7deab7867d5789437c61a92f7c0995e17c02f8777bb86c1b7b4ca1cb7a661b097a4029fd79de911879975e75798994cc788d0285782e51cd781109a07766822177618b32770e42f6762a5d3f752a4b1a7517cdda74b91d227419654373be092c73a2e21d72d594b57287dcb272292bfa71ef2da371e8de9771b04354712a565370d8fffb70c866cd
  | 5, 6 => 0xa1f3c0a6a15fc33da106abf2a09b099ea00122a09fce69379fa271e89f6fb87f9f6cda109eae8cbf9e53c3f29e475f629e1040f79debba6f9d7c73a79c861a659ba60e379b55cdef9b0786349ad58d1b9a94785a99c0afb2992a822b9916c58d98d5f418989703ca9807f4de9776da5f962babb195ccfaf9957eb20395646c7b9520014b93aeb5c09399eaf893684fe99308a44391e941649169644c91020cb78f1eb5168ec0617f8e61b0c78e42c0008e344e208df50a078de1080a8dd59d688d35e5898cb8c5348caa87f38c499dd68c1e74948b9f46bd8b84ec7a8b59eceb8afb3c338a92ed6f8a7c6c01892f7fb887c6da988774347f8706adea87059205
  | 5, 7 => 0xb2e53744b2cd8ad6b2417777b2301a2bb229599bb2292f7fb20548d6b153f9fcb1515941b142551cb02fabb1b029ae8faffe6b72af48925eaeedd948ae8bb86eae80ecc1ae76e62eae2c27c8adff7029adf895f4adeb1307adcd7710ad99e53cad758fbcad6c8295ad180bb2ad0dd1ddac8a089dac6e19feac5c9811ac44efb2ac4461baac10cebeabe1ec29ab7def33ab1db9a8aa8859cfaa29a917a9df8752a994d52da8d38ddaa88c0fd3a83935eea7d7a0bba73879aea71efd5ba7118a4da6e58fe0a6a69fb5a6597c81a543f737a52cc5eaa5106563a4ea823fa4e12b59a4cfa113a4869feda44b1811a4483f5ea427ef35a3dc3e1fa3a93688a31a125a
  | 5, 8 => 0xc4a64b39c477b906c3586d80c330a410c32b28cbc322d8e4c2cce36ec26e32b6c24473f5c240d00fc2146fd7c1fdcfa6c1e2531bc1e21f57c1b0d08ec183a263c17fbc9ac1426778c124a9eec08dd8bcc087182cc086ee10c0630767bfc2c37bbfb332bebf548206be9b0d30be7a340abe4cd688bda3834cbd831845bcfcf95cbceb6fdabcd4a4bfbc60b320bc18dd1fbbfaae96bbef6141bb450b3bbb3e2c85bae65a83b9e4b2ddb91c8cd8b8fa228ab8eb1c12b8964874b862b6a0b7e11edab7550b7bb7402953b6a1207db698f3edb68f0f04b65c10fdb63410b7b611fc4fb5b50a3eb581ab2db56f5718b50b2ceeb4cd6a3ab44a0874b384948ab325e3d2
  | 5, 9 => 0xd2c6c0d6d2b01556d290150fd1fc487dd1fbfbb6d1eee3f6d1721dffd1692c40d168bb2bd11d366bd1127514d10a0a73d000edf0cfac825acfa23d38cf5ef2ceceed0379cee4664bcee006cbce676a73ce0c3e23cdcd228ecdb92136cd37041acd167fabccbb0b7bcca704c1cc9300e6cc4c73c7cc2ef81ccc248338cc1476cdcc0a8e52caf58248ca7f5a98ca769bb0ca0e2c82c9fb638bc9d13870c9ad27abc9a567f0c986f8f9c940902dc9243722c90ba4ebc8eb8336c8acf433c870d6efc855b79fc7f5c03fc7e163ffc7c9a440c7c23b07c748a80ec6e9f756c6d74ba5c649bec2c6382b7bc6242583c5981224c58a7fcec56e2e5ec53680dcc532ce82
  | 5, 10 => 0xe55fcd53e4f64617e4f3e5abe4f3188ce4c2b443e3e339b9e3c1d732e3931bf6e303457ee28d6eb0e26d432fe24e2a76e236a178e23429cae1d7f0c0e162d8d0e121641ee1042818e00e3467dfa743eadf852577df6dd66fdeca4f68de872a32de622feade47d385de2e4f85dde7c5e2ddd5f545ddbcb15fdd6cabb4dcc22a69dca8dd9cdc552a74dc47a911dc421de3db4da194db463241db1e0c3cdafed361dac18e35daa022a9da765c03da2e9f5fd9c9b7bed9aa5902d9a39872d9a36e56d97f87add938bf4bd8e8f9d5d86beb13d7dfd7b4d77420f8d6d46918d604ba36d5f12505d5d12862d4f74782d4b6112dd464e8a1d3af844cd37e4e8dd3195e28
  | 5, 11 => 0xfa3707d6f9d8571ef99c2468f99701bdf96922cdf8e28d77f8dbcce7f8dba2cbf8d61bd8f8b7bc22f8ac716af87ad2f6f80811aaf71871dff705609af6d931a5f6b9c127f68ec198f602ae39f58df5e9f52e8b6df529597af4eff3a7f4bc1a41f4a13d35f4961c91f3f01701f32401c2f30ea9ddf302c1cdf20fe855f20b3972f1886b59f161040ff0696569f062ded4efb8dfdbeec1b847ee30414eed6e45f8ed280df9ed0bfaa8ec9530f8ec849f72ec489d3debdf3936eb82f204eb55d165eb3a1e25eaf844c9eaa575dcea6fb8abe9f72165e9bae589e9ab8079e86efd11e8004a91e7b62378e706d1a3e6c6a7e3e6adbb8ce680dc83e6222bcbe57fa91b
  | 5, 12 => 0xff0bfcb8feac6c12fe5a55e6fdd639d5fd862d45fd77891dfd3d3714fd3c3dd1fcb2cf7efc7626e0fc2323b9fbeffc0cfbb36f5afbb29d43fb7fdd86fb5529fdfb520a51faf67945faae0d6dfa6c9fa0fa587ca7
  | 6, 0 => 0x3537f899352ee47534ff152134d6177a34421b7c33eb87273352d818332976b232d2085432624a78300049142fa0b86e2f6d269a2f4207b62f0e75e22eddd8cb2ec86fcd2de2902e2d3836de2c9b71eb2c3cc13329ea52e629aa03b12962e93a286d092626a15690256e45e7241d2fd823b7f5d72329fa6321232dd120355bd42001ca001f9cacc51ef1044d1d1d25d51c751f171c4a1dc11a404ce91944d73e18e97c3c16bb6d7315d43e8b145db8a313e1957a1351829f124c7d471034f2250fd6416d0f85a7b30f699aad0f161e380ef334200e1f18990e08a3cd0af9e00c04c36f2003d8decd023e0b87018aaa500182928b0165ceae00c9958b0060053e
  | 6, 1 => 0x5a4c472b5a3787bf5a03f5eb59e07bb9595dcf5f56955d3e5636ac8654a275ab546d316053ef87fb5363749c535cd48d516491bd50825f8b4e1b95674dce4ba54dafe2f54c65983e4c0c82974c06e7864beb2c564b29f2c94a751f1f49ca48454798b6294779459b470002204637ada745ab9a48449fb971449839e444460e5c4441741444265af944099ede43e2c35c43bf601d43bc545e438ca306437d8b7f4356e3c1433ec29142f8330942e5c3df428713274202696241fb7eb641d7980d419231bb4149bbcb412fc6e540a3b3863e4935653e0a75e93ccc34383b801f053aed3f413acbc1763955af80390efd9138481177382d598f37bbfe1835abe04d
  | 6, 2 => 0x817645f380cc67217fb080fd7f6599de7f346c797ebff4367e60a3d17d0dd7437c91e56d7c5e53997c198fe07c14e9957be157c17bdf91897bac8feb7b80e0d17b69c6d27addb3737aa3c06379d2025a79b80d7479847ba0788d0285782e51cd7803523e77fc9e6275488a7c72d594b57276daf270d0580670ac3cd3709cc63270235e056ed843656e9c9e9f6dedb3126d53c9dc6cb46a0c6c6881536b5f37666b3e973e6a82152d6a00ee9669cb52bc69393e0e6921a5eb690b0e826877815a67f91058674d25b666096fec64c593d56446730f61c1332d5f3142055ee01e1c5d261f245cf611805cc2323a5cb978645cb0fdbf5ca9234c5c2c0a365b9ff6d7
  | 6, 3 => 0xae8bb86eae1a988cad8e852dac5c9811ac092051abd57362ab5134f3aa120ff1a99c654fa9550c6ba93cae5aa86a7c18a7ee708ea7cef30aa7305970a5e25b97a3b1d4eba323d1d6a0a8e826a02df9dd9fba57d59f9677639f7059159ed5c8239de7d92b9ad58d1b9aa1fb479a15e7e89a0f4b379852f4fe9816f00697d04698976864ab974433399734d2d79731bf2294b450c59480bef1947c008092bc0a07928b072692761f8991ef97289132a11390b5a53b904810c08fcb14e88e58c91a8d882dad8d6e38c78caa87f38c77ce8a8b84ec7a8b7f2d768a64f2ca8a4c3b8089728807857113ac856ec4e784868359837ea78482d511048268ca7382281756
  | 6, 4 => 0xe236a178e2065f60e1c2782edff51e1cdf966d64de4e3a7fdda09adcdb02d8fadae6b231daa42842da4f88efd94f56b4d8d4ca31d857ce59d7f91da1d614e71ed5faf238d5b63666d59c4180d32a41d6d2cb44ded1191397d0da2292d0b6ed31d0588d27d024fb53cf0e756bcee006cbce0c3e23cd133ccaccb48c12c9ca4074c96b8fbcc7a838b4c7902569c7097340c5ba9f02c57e2f84c2a4578bc208d707c1ca31ebc164af82c13e1e8cc0e48d2fbfbe005bbe2129a2ba5ee3dab9c634cbb9bca21db79a6cebb750cc4db70e598cb6ac893fb67a6c83b61bbbcbb5b50a3eb4e69fc1b3f20d61b36c735ab2b79cd3b0ecc6deb01c6963af7648c1aeea3562
  | 6, 5 => 0xfffcab18ff343c92fdf10938fd3c3506fc3f9204fc32b63ffbb4baa3fa590a6efa52787afa1ee6a6f908b37af71871dff6b9c127f68c5e80f66afed4f62dadc8f58df5e9f4a6a8c5f4610fc5f3ab496ff35d6f3df34c98b7f256cf10f21735f1f1258005f0f73589f0bb3d21f09884d1f022b37aefef21a6ee343dd0ee30414eed93737ded448ad2ed04c123ebdda1e5eb3fc7b9eb0c2bfdeaf3f0adeaadceb4ea3d2c9be9bae589e8bab34ee85c0296e7fe8f50e7ad1545e72101e6e7146636e702f0b4e6e06d29e6a2df1be68852d7e5b63f85e4f948cde40eb87ae3c1d732e23bf65c
  | 7, 0 => 0xfcde5778e3c1d732e335c3d3e054aec2dda09adcd56418a1cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db673a5c7a323d1d6788d0285782e51cd6921a5eb6888f6dc653667d8433ec291390efd9130ead967300049142f8f29321c4a1dc11c168bed1944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccf200000032320000cccccccc0000000330000003333000088888888c8c8c8cb3000000333200008888888888888888000000032323232
  | 0, 1 => 0xcc00cc00cc00cd111111111111111cc00cc00cc00cc0222222220000000088880000c8c80003222222232322222cc444444cc444447232000032320000
  | 0, 2 => 0x8800880088008803200320032323232cccc8888c0c08082222000022220000cccccccc8888888b3330000323200004444444400000003333000033330000
  | 0, 3 => 0xcccccccc04040404000333300003333cccc888800000003030000030300000cccccccc04044447300330000000000cc00cc00cccccccf232323200000000
  | 0, 4 => 0xcc04cccccc04ccce301230123012301cc000000cc00000323232323232000088008800c8c0c8c3311000033330000c0c0c0c0c0c0c0c3232222232322222
  | 0, 5 => 0xcc00cc00c0c0c0c2222222233333333cc44cc44cc44cc47333000022220000ccccc8c800000003301330101010101c800c800c800c803000300030303030
  | 0, 6 => 0xcc00cc00c800c803200300032003000cc44cc44c040c0433330000000000008888888888880003200000032000000c8c88888c0c00003300320033003200
  | 0, 7 => 0xc0c0c0c3301330133013301c8008800c8008803300000032000000ccccccccc8c8000323222220000000088008800c800c800303030303030303
  | 0, 8 => 0xcc00cc00ccc8cccb30000003333333300000000cccc0002222222220202020cc00cc0004000403300220033002200c0000000c0c00003210321032103210
  | 0, 9 => 0xcc00cc0088008800000333301013333c8c80000000000033330000303000008888888888888080101333301013333cc00cc00c000c003300333333003333
  | 0, 10 => 0x8800880088008a222222222002200c8c8c8c8c8c8c8c9111333311113333040444440404444703030303030000088000000cccc0003333333330303030
  | 0, 11 => 0x8888888b322000033220000880088008c0c8c0f20032000000000000cc000000cc0003333333301010000cc00cc000c0c0c0f310331010101010
  | 0, 12 => 0xcc44cccc00000002200000022000000cc00cc00cc000003333000000003333c0c08080c0c08081111111133333333cccc8888c8c8888b333010133330101
  | 0, 13 => 0xccc8ccc800000000101010133333333444444448888888b30030003300300000000000c8c88889111111101010101cccccccc0c0c0000033003300000000
  | 0, 14 => 0xcccccccc00000320032003200328800880000000002222111122221111cc00cc00c80000011112222111122228888888844444444033333300003333
  | 0, 15 => 0xcc000000cc00cc03333333333330000cc00cc00cccccc03333222233332222c0c0ccccc0c0c0c00000000030300004040404040404040032000000320000
  | 1, 0 => 0xcccc00cccccc0003333303030303030cc00000000000003333333332323232cc44cc44cccccccf3332222333300004444444444440000101010101010101
  | 1, 1 => 0xc0c00000c0c0003333333330300000cc00cc00cc88cc8a2222222222233334444444440404043333333300003333c8c8c0c0c8c8c0c3300333333003300
  | 1, 2 => 0x8800cc008800cc03200320030003000ccc8cc00ccc8cc0330033033300330300000000cccc888b300330033033303c0c0c0ccc0c0c0cf232323230303030
  | 1, 3 => 0xccccc0c0c8c8c0c0033000000000000888888888c8c8c8c303030003030300cc00cc00cc00c003300330000003300ccc80000ccc80003030101030301010
  | 1, 4 => 0x8888888888888803333332200000000cccccccc44444446200220033003300c0ccc0ccc0c0c0c3232323232323030ccccccccccccc0c0000000003030303
  | 1, 5 => 0xcccccc00c0c0c003311330033113300c0c0ccccc0c0cccc000333300000000c0c0c000c0c0c002220222022202220c040c040c040c043322332233223322
  | 1, 6 => 0x444444444444cccf3110000331100000088008800000002323222223232222c8c80000c0c000022002200222222220000444400004447333111133330000
  | 1, 7 => 0xcccccccc88880003030323230303232c4c4c4c4c0c0c0c3311331111111111cc0088000000000000000000101010100cc00cc00c000c3333111133331111
  | 1, 8 => 0xcc00c000cc00c3333222222222222ccccc8c8ccccc8cb311331100000000ccccccc0c0c0c0c333333003333330000004444cccccccc022000000220000
  | 1, 9 => 0xc8c80000c8ca2003333220033338800880088000003333323230303030c0c0c0c0c0c0cccf300000030000000cc00cccc00000003311331133003300
  | 1, 10 => 0xc8c8c800c8c8c80323232303232323088880000cccc0000101030301010303c0c00000c0c0c0c003300330022002288008800cccccccf330333000000000
  | 1, 11 => 0xcc00cccccccccccf333333310101010c8c8ccccc8c8cccf3333232323232328888cccc8888cccc000222200002222c0c0c4c4c0c0c4c6200222222002222
  | 1, 12 => 0xccc8ccc8c0c0c0c0000000000003333ccccccccc0c0cccf332333233323332ccccccccc8c8c0c33330000333333330000000044444447300330011001100
  | 1, 13 => 0xcc00cc00cc44cc47330333033303330cc00cccc0000cccc0330033003300000c0c08080c0c080b300332233003322000000000c0ccccf311333333113333
  | 1, 14 => 0xc0c0c0c0404040433003300330033334444000044440003232303030303030cccccccccc00cc03232323232303230cc004400cc004403333303033333030
  | 1, 15 => 0xc0c0c0c0c8c8c8c8033002200330022ccccccccc8c8888b33333330000111180808080c0c0c0c33003300300000000c0c0c0c0c0c0000101010103030303
  | 2, 0 => 0xcccc0c0ccccc000333333333333c0c8c0c8c0c8c0c8000030303030303cc00c000c000c000101000001010000cc00cc44cc00cc47333303000000000
  | 2, 1 => 0xcccccc00cc00cc00000000000330033000c000c000c000f333332233333322ccc00000ccc00002222000000000000cccccccccccccc02222202022222020
  | 2, 2 => 0xcccccccccccc888b333333333223322cccccc0000000003333333033333330cc88cc8800000003131313131313131ccccccccccc0ccc0000003300000033
  | 2, 3 => 0x33223300332233000044004400440046222220022222200cccc0000cc000000000030300000303cc88cc88cc00cc03030303033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80a039834180b3028101460400800c0a09041818020730200c0e60503004c0a0401980802003
  | 4, 0, 0 => 0x288842014080680200402868401440f834021e40e8343814402070020740d8401a014028681001402840320340c02002174028402c014028541a144098481a0c402834101140800c1e074068201c074
  | 4, 0, 1 => 0x80640607402834102e4028b410014080580207416034380c4158341001402840540140c02052014028105001408034180040289c100140903402074028404c014028944801402834100c40800446074
  | 4, 0, 2 => 0x20a0020740800c7207402810420e40281002384028486e0140682018074028206c014028406a0141a0343833402820640c40283462144080345c004028c010014028405e0140c020020f40d02002074
  | 4, 0, 3 => 0x80bc020740281082014028807a144068205c074028408001402810023f40f8407c0140682002004028207a0140284878014080042e0040288028174028200217406880741441d8144a014068e810014
  | 4, 0, 4 => 0x811c0200402880280f42308402454028341044402820020f4040042e074028341033402834061e4020841c0740803406074080a40200402004700740f84086014029081001408034060c41a03448014
  | 4, 0, 5 => 0x8064020040286410014028341c4a40686010014040041e0740680c3c0741d8349a014029301a4b4040a4020741d8d01a01402894024a402104020740292410014020040e3f40292010014080041e004
  | 4, 0, 6 => 0x2801002074028484a014028401255402868024a40c820020740f8404a014028344054402834285340c0206401402894a433402894100e40288402514029301a33428014080140293c1001402834024e4
  | 4, 0, 7 => 0x1a034a433402840b201402840b001402894100c4028481a0e4028404057409834100c40f8401a0e40289c024a40803402004028344014410804a207402834184a4028341001402810aa0140283410564
  | 4, 0, 8 => 0x680416074029841a1440f840340140f9801a01408034065f4029781a204028042e4a402840025d402868100e40c020b8014068043c0040688028074068200207402820025b42d0401a0140215402074
  | 4, 0, 9 => 0x28406a0e41a034100c402804940f40299410014028481a0c43203442014028b4100e4028a4024a402848340140e834c6144040c8020740f8401a0c4028dc10014028404a034028405a2040283410624
  | 4, 0, 10 => 0x348403401406860024a402820520e40f834100140f8400217402840800e4028f810014080940607402868100c4028202e0e4028104201402880286640282002684068209a0c40819c420140282002664
  | 4, 0, 11 => 0x28481a44408034426d402848020f4029b01001408034026b41d8146401402820181740f840020f4028485201412860100140284034034028201c0f40f840520140208402074028480217408034d4074
  | 4, 0, 12 => 0x28944014402834427240289410014080344271408034060040903430014028400617402820180f40288402704378341001402834024a402820520c406820026e4028489201406860100e40806806074
  | 4, 0, 13 => 0x688402774080341c004028200276402840060f402834100e406860100c40800c2e07410804e007402820187540283442744029cc100140d06010014028489e0140680494074028c8024a40809402004
  | 4, 0, 14 => 0x2820640e40289438334028481a01402840b00e402820025740680c16074028400223402820027840e834100140f8401a01402810380141282002074
  | 5, 0, 0 => 0x81fc420103a9f80a25108cd4207d108040ea1308068420c50e83442010f2814f80d1085140a10260341ca0508124aa015028401a7b00a9400a490087940a1006804f4a50028403201502834021e1fa814201c0703d40a100d038f2a500812402075
  | 5, 0, 1 => 0x2841062100a84030291080540a55148043ca05410344214508154520103a8000a1a0400500a0d0400500a50028409e01502840846300a89442010391540a210095c3ca7e02894aa01508084025703a814200d10a0540a04108040ea05080042e805
  | 5, 0, 2 => 0x28401a21462814200d0722d514051288402a50028404a0e5029301a010a2814202d070e140a100d22402a0544084021e5068841c1e03a81438010a03d41a011c0780ea054388402685420141a010f28150c1042805456100688402a840803402075
  | 5, 0, 3 => 0x8034aa1800a814202900a0140a103280470a053e0351214502954020f0f2840aa010781d4a0050824802a050803522015028405a2100a81420900083d40a10318041ea05080051e0f547014200107a8000a0d040310fc340694802a104688402075
  | 5, 0, 4 => 0x28040320103a834021e038fd40a990688402a0508035300e50288402970f281490550087940a104825802a054a83410015028405a0e3ca8142094108054fc501a03402a0508035120c508034420149a9f868210085d42018108041ea0508194420e5
  | 5, 0, 5 => 0x2a18202500a814204c0d00540a100688496a84028406e015028409e5500a8142017070e140a101288002a0508005000f528014209b00a81420080085d40a1010838d0a054d084021e502840023834281420192a8054f80d108500ea05069ec021e5
  | 5, 0, 6 => 0x2a7c200d00a84c0a0d0400540a10040a402a7e1a034423350284042014f28401a210080140a2d108043ca1006a4030015028401a9d00a8405a210081d4a0130803418a1308084181750284120013aa8142017071e540a10129541ca0508034029c5
  | 5, 0, 7 => 0x2834a4010f28401a520081d40a10448042ea101080548075028414601342814200d51005420192a8040ea0508034400e550814980d00a814202500a814fc34108041ea0002820021743f0d01a5500a81420891b00543421008780ea0d2a860021e5
  | 5, 0, 8 => 0x6820420103a8141a1c0095140a081908402aa608034420150283440010a29400a0d0087954a100688422a500803402075028401a552b29400a100096d40a100688466a0508038700f502835120800a8401a1800a0140a86080341ca0508020020f5
  | 5, 0, 9 => 0x289438010f2814204c0085d40a150803402a101287002075028401aa9072815500d0400540a10068854ea1308084180f5098401a55062814200e3c83d400100680c0e8050812042015028401a0e502814f8210a1994a005080681ca000282052014
  | 5, 0, 10 => 0xe8401a1c00a81432041080540a1012ab402a10068601001502841120107a81420252a8315140d1080558a0508035560e542014240d00a81452210087940a42108043ca10148840207508108420103a814206c1083940005040041e80508034aaaa5
  | 5, 0, 11 => 0x2abc200d00a8141a55008794200d2a8040ea0508194a401502840aa012da9401a010f01d40a7c0682002a210085c3c0750284038012ba814200d4800543e050803402a0506884661e508034423303a9400a101b80540a10570841ca050806840015
  | 5, 0, 12 => 0x2834380e0f29400a10328054261010830eaa10068701c0750292042010f284090210081d4261006a4018a050803566015028404201592814201a2a839420550c17002a0508034400c502834421458a815600d1080540a860806802a50028405a0e5
  | 5, 0, 13 => 0x28401a55312814204c0083d4a00508004d0a000686010014028401aad072814201a00a8140a340682002a0506954024a53f094420103a814200d00a0140a105b0841ca050808402b550292442010f281420191080542049108040ea050803568015
  | 5, 0, 14 => 0x8034023f2fa8401a900081d4200d318040ea10068051e075470401a0103a814204c2480540a101b95402a050803462015098409e21062814f80d0e05140a10068856ea0512ab4021e50c810420103a9400a100b83941a1c008500ea05068209a015
  | 5, 0, 15 => 0x28404a013ca92042010f01d40a252a82002a7e1a0344201502840ca2119a84042015901d41a18108043ca05080b4aa0e502841242100a884020f0f01d40a5e0687002a0d2a8043c0750283520010f28141a630087940a0d00a3c3ca8e02834021e5
  | 5, 1, 0 => 0x28405a1c00a8141a014007940a100682002a10068050007502840122100a81420200085d420340695418a055c034380e50e8404a2100a8ec0a0d0400540a10128047ea050c884021e508064420103a8401a201d00540a103295402a050681042015
  | 5, 1, 1 => 0x2840aa1707281420201e80543a105d88402a05080b552015028401a015d29400a120680540a86080042ea05081540268502834400800a8149e210087940a1a0e0043ca10278840207508068380103a814200d1005140a0d568383ca500284002b95
  | 5, 1, 2 => 0x28401a0e1fa81420461080540a1006af402a1308034420c50284178210728141a55040394d2050803402a05128841c1e508094420e03a8144a011c0794a005080381ea05080695a015028407c5500a8404a011c01d508050809402a0508068aa0c5
  | 5, 1, 3 => 0x809402071fa8000a0d1005100a101080580a19108043c0755f840342100a81438010a19943e100695402a05080841c5750284002382ba8000a0d0400501a04108040ea05080357c0150e8401a2107281420010ba8143a100680470a5002840920e5
  | 5, 1, 4 => 0x5f8401a2106281586100680540a0d070e03ca10068387007542014200d0729400a103600540a10100041ea0508035120150283410010f28401a080081d40ac20682002a0508154520e5029f04a210a2800200d008010200d1080582a050802064015
  | 5, 1, 5 => 0x28341c790f2814202100b1d4200d071e40ea0506820024a508060b82100ab18200d1083140a102a8381ea050d2b4021e502840841c00a8158a0d0400540a0d108043ca10068840207502a18200107a8401a211717d40a10620841ca0509034aa015
  | 5, 1, 6 => 0x283442012528001a080081d00a100083d40a050d154100150287002170f284038010b81d40005040c80280506af8021e502841922100a8404a550c00540a7c0685070a050803438335080341c071fa8408c210081d40a106408402a1306884181e5
  | 5, 1, 7 => 0x28409201502b303a100680540a0d448043ca7e1a194420150e840342100a8401a890081d40a10568042ea0508120380150284034011fa81420550605d40a1006b2c02a05081301a0150284098ca00a814203e00a0140a100d004f2a050803406075
  | 5, 1, 8 => 0x42014201a00a814200d00a2d40a10168841ca050695402cf5028405a011c287c200d00a0141a21008780ea0510804b61e508084025b03a9f80a250e0054f81d0688428a050808402ce502834aa08062814206c2a80540a101294802a050808466cd5
  | 5, 1, 9 => 0x8070020f03a814200410805508050803418a05080b40279502b2442010f2814202100b4540a102a8a418a1006954026e502894102100a8143421070794201a108380ea0508034480150286802380f28401a550c0394a0106803402a100d00470075
  | 5, 1, 10 => 0x28407c2100a8141a180400540a100c87002a50028401a0e5028415a0107a81420550603d40a7c0d08428a05568042e1e50292038010f2840de0d2a8054201a0081c7ea050803402535029301a010f2840980d0081d40a1c0083c3ca0508034a40e5
  | 5, 1, 11 => 0x28401a016a281420010b9e54fc861a03402a052a82002175028b4420e0f29400a25008794202d108380ea500809402075028409e1c00a8141a52008514200d698040ea050808402d25028404a2119a81420485680540a0d040841ca05108059c1e5
  | 5, 1, 12 => 0x2840842107284008210081d40a102100470a500e8401a015028404a1c07287420210085d43e100688402a1010805a2075028401ad600a814ca210087940a1044804cca05080042e3f508194420103a8ec0a100680540a0d10805aaa000281042014
  | 5, 1, 13 => 0x28481a2100a8142055061d540a10068cc70a0506885b6da53f0d01a1c00a81442013407942021009a00ea0508035b20150284042016c2814202100ae540a1006b5c02a500284002575028412401502874200d1085140a10148841ca100d15430015
  | 5, 1, 14 => 0x2840345200a8144a1c008514a005068383ca100c87002075028842e0e0f28155a01078794a010068380ea101085c1c07508034aa1806281402171c07940a55040a402a100085c70075028341001072a100a100085d40a860803402a056e0401a015
  | 5, 1, 15 => 0x2841500d10281420481083940a102400470a050809520015028404a6300a814202500a3d51c050809402a1d081084201502841be2100a81490ad008795bc05080341ca05081540276509814240d00aa100a0d0400540a1006b7402a0508034aa0e5
  | 5, 2, 0 => 0x3f0144a011c28400217038fd41a2100b540ea050d0204201502840322800a9f868851080540a10009e41ea000208402074028401a01502840580d1083140a55040041ea0508124420e508094302100a81420e01083940a252a8043ca101295402075
  | 5, 2, 1 => 0x288402d80f28141a1c0a0395c40d108048aa05080940280508034420c70a81420550095d40a0d100043ca1308034380c508034400103a87420210083d40a100083c7ea1d08034aa01542014202900a9400a7c0685140a7c108502ea7e02894420e5
  | 5, 2, 2 => 0x2834420167aa100a100083d40a105708402a0508035200e5028401a63072814200d0723d51c05080341cae5028401a01502a181a010f2a18200d0081d420340688466a05080340200502b901a0800a8150425108055c6050803402a0506820420c5
  | 5, 2, 3 => 0x29f084210a2814c2100680540a2510805cca0558034420e50803430210729f80a0d0400540a210703c3ca10108381e07502835ba010f281402380787940a100695422a0508034024a502834aa0e0f284002380781d508050803488a10069541c075
  | 5, 2, 4 => 0x284032210728141a1c00b6940a107408402a05080640238502841ce0d00a9400a1a008794a0100d0040ea8402840920150815430010ba8401a21009b940a48108383ca0524004701e502840342119a814580d0e00540a600695402a50028405a015
  | 5, 2, 5 => 0x28341001062874200d3180540a107688402a05080341c8053f0d04a2100a814202100bb140a0d3180428a8e0283402145028401a0175a84032280081d40a100e004b6a0d2a8601001502834021e50281420ea108054200d0081d40a050803402e95
  | 5, 2, 6 => 0x2841e2210728141a080081d40a1006ab402a057803410015028401a55062840de0d1080540a10290042ea053e084280f502841de2100a814204f1083940a100d0701ca05082d842015029f01a550a2814204f008e140aee0682002a100083c0e3f5
  | 5, 2, 7 => 0x8154302900a815700d10bd551c101a03402a0508035e80150284032011fa8142025070e14200d0081c00a0002834024a40283556010f29400a100692d5e6050682002a1006aac02075029b042010f2814200d790054206c108040ea050809410015
  | 5, 2, 8 => 0x47014201a00a8142025071e540a101695402a7e1a034420e53f0d01a011c2a380a107d00540a1006805f2a5002834100150286838010a281410210085d508100686002a050803402f85028401af707281420f610805456100695402ae502834021e5
  | 5, 2, 9 => 0x2840605500a8141a1c060514201a0c08402a0575084021e508064420e03abf0200d10805420550c0041ea050d154021e508064023803a84034550081d40a10069545ca1308094420c50803402fb03a814201a4800540a100d18c02a0508068028f5
  | 5, 2, 10 => 0x29801a014028401a550601d40ab80687002a500284052015028401a5219a9400a1021005400051282002884028409e01502a641a5500a814f80d31851504340688402a05080b4380e502bb442010f2814200d0403940a10048841ca0d0e0043c075
  | 5, 2, 11 => 0x284042013b29400a10068cd420190081c7ea10068a0020750284042330ba8d01a2100b9940a10068841ca050806802805028404a8900a81420520083d40a103287002a05040a442015028355a010f2814202d548394200d568040ea0506954181e5
  | 5, 2, 12 => 0x28400200d00a9f80a252900540a08108041ea05082f042015028401a0c4028141a550400540a1006af41ca050807002685098401a0c1c2814200d7f80540a0d0400428a7e029301a0150284042017f29400a010b8794a0100085c0eafd028401a015
  | 5, 2, 13 => 0x3f0d0342100a814200d448394fc500289402a05080354433502a18210300a814207d1080543a100688402a10069545c075000141a08072014200d00c0940a108088402a05080481a01508034aa01002814201c0b8394261006884c4a500284090015
  | 5, 2, 14 => 0x8034420e03a81420210716d40a10008e0b6a84028401a01506ab4021e03a81438010a05d4fc0d108060ca053e03442545028420a012ba8003e10068050200d018040ea0508108aa015028401a01822814204c1280540a25108048aa05781301a015
  | 5, 2, 15 => 0x295402170f2840aa010b81d40a100695610a0508084660f502840340e1c281420900085d40a10318042ea05080042e8f502841882100aa380a100085d40a100695466a050823442015028401a0183a8141a210707940a104408402a050806810015
  | 5, 3, 0 => 0x8034027903a814200d0403140acc0803402a0d2a82002075028419021072814200d2a911400050903402850080343001512884021e03a84030210085d4a0050083c3ca052a8206401528040020f03a8401aff0081d40a600688402a84098401a0c5
  | 5, 3, 1 => 0x508120aa0152801490010f283430081080540a0d009e43ca1006804183f5
  | 6, 0, 0 => 0x4034210081d40a100682042016000401a550c00540a1010804286660284068210083d80005080b44201502840680d2a8058fc050803438016029f020210083d80a7c08034aa01609814204f10805a1205080344201600014f80d1085140a100c834420160284034210087980010068040e3f5
  | 6, 0, 1 => 0x284042010b8798a005610401a016000141a08108054a0050803402a0602bc0206c1080580050028401a015028401a210097d82605080344201679814200d0e00580a100687002076029f0200d31805820190688402076028401a1c0083180a1012884020e6028401a2100c29800050d084021e5
  | 6, 0, 2 => 0x28401a2100aa98000508034423350803442010397d8260506884021e6098401a210081d8fc05080944201602b18200d108058261006884020c6028401a01071e58000508094380155f814200d1080580a106803442016028401a210095980a1006a2442016028401a01070e18a00508034021e6
  | 6, 0, 3 => 0x28401a210704580af0080944201600014200d0e03940a10108041e1e60001420481080540a1006954021e602b08200d2a80580a102603442016028404a210083180a10858344201600014200d2a8054005002834021e50001442010b8794005008034020750004042010b81d40a100687002146
  | 6, 0, 4 => 0x3f0141a210085180a1077034420e6028401a210603980a100680418386000141a1c0085140a8208034420162801420251080580a1d080344201602b14200d2a80580a100d084020e6001f80a251080540a7c08034420163f014200d1083980a1024084021e63f014200d008e180a101288402076
  | 6, 0, 5 => 0x1442010787940a100688402626028401a210701d80010108041e075028401a2100b9980b0c080344201602bc0200d1083980a100680470076000141a550087940a101a03442016000401a550081d40aa806884021e6082a01a210081d80005080352001500014200d00a3d4008e028401a015
  | 6, 0, 6 => 0x28401a01038fd80a7c06884021e6028405a21008398f810068840207600014200d00a014a00508034420e63f040680d108058000508064420150001490210087940b0f0803442016028401a2100c399e60508034420e679814200d008e1800100686042015028401a2100c3580a1016834420e6
  | 6, 0, 7 => 0x28403421008318a00508034020e60284042010b8398007e1a03442015028401a216d80580a3406884021e6080d01a210081d80a100688402ac6028401a2100c418000508094420e5000142025008e14203406884020c63f014201a1080580a10129544201600014201a0e00540a101288402146
  | 6, 0, 8 => 0x283442010f2b180a100688402da6028401a2100a8180a10160344201628014201a1080580005080341c38500014200d0400540a1006954420e60284034210081d90850028401a0160004032210081d40a10069543001602a18200d1080580af00806842016028401a210a03980a100680428386
  | 6, 0, 9 => 0x2b14200d1080580a10108041c0f6000000a0d0400500a1006954020e600014201c0085d40a0d10b6c021e6028401b12108058fc0508034a4016028401a2100b858260508034380160004c200d1083162250028401a01652814200d1083980a1006884021e600014200d071e540a100688402f56
  | 6, 0, 10 => 0x14201a108394000508068023850283442010f3698a005083b81a01628014200d0083180a101080418176000141a21008794001006884020750001420210096d40a100d1544201602840342100851800050803512015028401a21009158fc50028401a01642014200d2a8058fc050808402176
  | 6, 0, 11 => 0x2c00200d1080580a10540343801602841c80d2a80580ab80803442016028401aad108059e650028401a016028401a551083180a100688402b1628014200d0081d80a10108042e0760803442010f01d8a005780401a01602bc020210085d80ac206884021e6028401a2106051984100688402076
  | 6, 0, 12 => 0x2841dc0d2a80580a1006954020c600014202d1083940050028404a0150003442010f01d51405080344201602a1820340680580a7c0803438016098142025108058fc0508084020f6080344201039158fc0508034aa0162801420210085d80005081301a0153f014200d108cd8000508070020f5
  | 6, 0, 13 => 0x28014200d2a80582605080340238602840aa210085d80005080840268528014200d0085180a10108042817602840680d0e00580a108983442016028355a21008799e60508034aa016028401a181080580a10108041e07602bc020210083d80a10069540207602bc0200d2a80580a1010804180f6
  | 6, 0, 14 => 0x2840aa291080580a1006884020e6028404201061d58000508094aa0150284068851080580b150803442016028401a90008319140506884021e62801420491080580050028401a0e50001420210b83940005080042e38502834aa08108058a00508084020f602c50200d108058260508034420e6
  | 6, 0, 15 => 0x14200d2a83940a1054034420e602841500d008e180005430401a01502840aa210083da2e0508034420168b014200d1080580a100c884020764204c0a100680580a1010804280f6029f020251080580a10069540214600014200d100054a00508034024463f014680d10805908050803442016
  | 6, 1, 0 => 0x3f014200d1080580a7c08034420e609814200d1083180a7c0803402386028401a210084580a0d108041c1e60803442010701d800050803402a0502841c80d1080580050028403401502840682510805a2205080344201609814201a1080594250028401a0160001420210703d4000508004700f5
  | 6, 1, 1 => 0x401a1c0081d4000508068aa01502842320d1080580a100695402806028405a0d1080580a100688402076028401a21008318f81d080344201602840680d1083980ac2080355601602840680d008e180a7c068840214608034aa181080580a1006c6042016028401a1c0087980ac20803438016
  | 6, 1, 2 => 0x2834420106079820ee06884020760803442010601d800500284002175028401aad008798200d8c08402076028401a210095180a7c08068420162804c0a1006805826050808402176028401a211700580005080355a01500014200d2a8314fc0506884021e63f0401a210081d8000506870021e5
  | 6, 1, 3 => 0x141aad008794200d108b802076028401a2100c698a00506884021e6280401a210081d80a100688403066028401a21008519e60506884021e602840681a108059e6100688402076028401a550400580a1012884021e60283442010f01d80af006884021e6780401a210081d80aee06884021e6
  | 6, 1, 4 => 0x141a55040054000512884021e5000404a210081d4005002840020f5028401a210707980a1006804701e602b08200d1083980a10068841cf560001420550085d4a005082a01a01602b08200d008e18fc0508194420160981420210083d8260508034aa01600014200d1083940a108d83442016
  | 6, 1, 5 => 0x283442010a07980a1006884024460803442010a01d8a0053e0401a016029f020210085d80a10068840308600074200d10805400500284092015028401a21008cd80ae2080344201602840900d1080580a1006a2402146028401a2100c7180a1006c48420e652814200d108058a005081301a016
  | 6, 1, 6 => 0x284068210085d942050803442016000141a210707940010068841c075000141a011c07940a102f03442016000401a011c01d40084028401a015028401a2100c7580a1006870020e602834aa210087980005081545201508034aa210081d80a1006a4042016029f0200d10851800050808402575
  | 6, 1, 7 => 0x1c4100688402076029201a210087980ab808034420e6028423c0d1080580a100688402806029f02042108058000508154020f502841500d2a8058a005080d01a016
  | 7, 0, 0 => 0x3f014200d10805800050803438015028401a21008398000506884021e5000401a210081d40a1006884021e602b08200d1080580005080344201502840680d1080580a7c08034420160001420210083d4000508034aa01502841500d1080580050028401a0150001420210085d426050803442016
  | 7, 0, 1 => 0x14201a108054000508034420e500014200d008e140a100695442016028401a210085180005080944201528014200d108059e6050803442016028401a210081d80af0080344201602841dc0d1080580a1006884020c6
  | 8, 0, 0 => 0x50803442015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 58
  | 8 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fdad003fdadffc0252003fdadfffffff003fdadffea77b003fdad
  | 0, 1 => 0xf0c1c1f00158840f3e3e0ffc0252f03fdadfffffff003f9a4f03fdad
  | 0, 2 => 0xf2a3600f3ffedfff5bdef02a529ffea77bf03fdad0000000f03fdad
  | 0, 3 => 0xffc02520fc0252ffc0252c03598cffc02520f002400f3ffedffc0252
  | 0, 4 => 0xffe3f20f2a360003e1a0fffffff0f3fbec003fdadccb5b9cfffffff
  | 0, 5 => 0xf35bccfffffff0f3fbe4f02a529ffc02520f002400f3e3e00c35b8c
  | 0, 6 => 0xf3e3e00c3e3a00f35bc4f000000ffea77b003e1a0fff5bde0f3e3e0
  | 0, 7 => 0x3598c0f3e3e00f3e3e0003e1a0fffffffffc02520f3e3e0334a463
  | 0, 8 => 0xf3ffed003fdad003fdadffe035a0f002400f3e3e0003598c0f3fbe4
  | 0, 9 => 0xf2a3600fc0252f000000f03598cffea77b0fc02520f343c00ffe3f2
  | 0, 10 => 0xf0c041bffea372fffffff0fd5ad60000000ccb5b9c003fdadfff5bde
  | 0, 11 => 0x2a529f03e5a90f2a7610f00240f001c0dffc02520f0a6610f15ac4
  | 0, 12 => 0xfc0252002a1200f3e3e0f000000ccb5b9c003fdadffffffff03fdad
  | 0, 13 => 0xffc0252003fdad002a5290c3e3a0003fdad0000000ffca673f0c0012
  | 0, 14 => 0xfffffff0c1c1f0f00240f02a5290f3e3e00fd5ad6ffd5ad6ffc0252
  | 0, 15 => 0x3e1a0fffffff0f3ffedfffffffcff5bde000a4210015884f001c0d
  | 1, 0 => 0xf0ffdbffcb5b9c0000000fffffff0f3ffedfffffff00158840000000
  | 1, 1 => 0x300a421fff5bde0f3e7e9ffea77b0015884ffc0252fcbffbd0ffe3f2
  | 1, 2 => 0xf2a3600f343c0ff3ffed0f7e3e2003fdad0f3e7e1ccf5b9efff5bde
  | 1, 3 => 0xfcbffbdf000000ffea77b330a4610f3e3e00f00240f03fdadc03598c
  | 1, 4 => 0xffea77bffc0252ffd5ad60f3e3e0fcf5b9effffffffffffff000a421
  | 1, 5 => 0xff35bcc0f3fbe4cff5bde0fc0252cc35b8ccfaa3780c35b84fffe7fb
  | 1, 6 => 0x15884003f9a4f0c0012ffea77bf03598c0f2a7690000000f03fdad
  | 1, 7 => 0xffea77bcff5bdeccb5b9c0f15ac40f002400000000f0c181ef03fdad
  | 1, 8 => 0xf081c1dffea77bfffffff0f00240ffb5bdcff3ffed003fdadf000409
  | 1, 9 => 0xfc02520fea3720f2a360fff5bdeccb5b9c00341800fc02520f3e3e0
  | 1, 10 => 0xff3ffedffbfffdf03fdad0340042c03598cf0c041b0f3ffedcf80250
  | 1, 11 => 0xffffffffd5ad6ffffffffffffffffea77b0fc0252ccb5b9c0fea372
  | 1, 12 => 0xfff5bde0000000fff5bdefffffffffffffff03fdad00158840f142c0
  | 1, 13 => 0xf3fbe4cfbfbfc0fc0252f0c1c1f334a4630ffe3f2000a4210fffbf6
  | 1, 14 => 0xcc95a940f3e3e00015884fcb5b9cfffe3f2ffffbfe003e1a0fcbffbd
  | 1, 15 => 0xccbffbdf0c1c1ffffffffffc0252ccb5b9c0f343c0334a463000a421
  | 2, 0 => 0xfca6730fffffffcf5f9f034a4630c3438000000000f3e3e0fc80210
  | 2, 1 => 0xff3e3e00001c0d3040403fffffffc03f9acf000000ffffffffcaa739
  | 2, 2 => 0xffffffffffe7fbff00240ffbfffdffc0252ccb5b9cffffbfe00c0012
  | 2, 3 => 0xff3e7e90001804ff2a769f03e1a00340042fffe3f2ccbffbd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fffaa38000fff9000aa3ec00aa283ffaa3e000aa2837b00003ff
  | 0, 1 => 0x50c1c1f55d7c84af3e3e0aa28000aa28000aa3837bffffc84ea39000
  | 0, 2 => 0xaa28360ae383fffa39318aa28000fff937bfa3900055d1000fa3fc00
  | 0, 3 => 0xffffc0005c03fffa39000c831000ffffc84af38000af3efffeeb9000
  | 0, 4 => 0xbffefffbb6ef60aa3e000eeb9000aa283fcfa3fc00ccb139cea3937b
  | 0, 5 => 0xaf3839caa2effffffffe4fa39000feb9000bf7ec00ae383e08c3039c
  | 0, 6 => 0xaf383e0ae38380fff9384fa39000aa28000aa38000ea39000ae3e3e0
  | 0, 7 => 0x39cbf7efe0aa38360aa38000fff9000ea39000aa283e0334ec63
  | 0, 8 => 0xaf3e3ffaa3efff0006c00aa28318af3e000aa3e3608830000eeb93e4
  | 0, 9 => 0xaf3836005c6fffea39000fa39000aa2831815c6fffaf38380affe3ff
  | 0, 10 => 0x1baa28360eeb93ff55d7fff15c6c84ccb1000aa2ec00fff939c
  | 0, 11 => 0x37baa3e000aa2ef63ae380005001c00ffffc00af3ec63efb9084
  | 0, 12 => 0xfff9000aa28000af3e000fa393ffc83131855d7ffffa3937bfb7fc00
  | 0, 13 => 0xefb90001146fff55d137bae3e380000037b55d7c00ffffc0050c1000
  | 0, 14 => 0x5c6c00408101faa28000afe8084af380005017f7baa2ec8455c13ff
  | 0, 15 => 0xaa3e3e0ffffc00af3efe0fa3ff7bcdf139c0006c0044910844001000
  | 1, 0 => 0xfaffc00feb939caa38000fff93ffffffffffa3fc0055d7c001146c00
  | 1, 1 => 0x320ec00fff9000af3e3fbaa283ff55d1084fff93ffeeb939caffe3e0
  | 1, 2 => 0xaf283e0ae38380ef3f3e0af7e3e30006f7baf3efe3ccf139feeb939c
  | 1, 3 => 0xfeb939c5001000aa2ef7b330ec60af3e380af383e0ea3f000ccb1084
  | 1, 4 => 0xaa28360ff39000ffffc84aa2e3e0dcf139ceeb939cfffff9c0006c63
  | 1, 5 => 0xff39380ff3ffe0cdf13ff05c0000cc31380aa28378ccb1384af3e3fb
  | 1, 6 => 0x55d7ffffa3fc000000000ba2ef7bea39000aa2837b05c0084ffffc00
  | 1, 7 => 0xfff9000ccb13ffddf139cffffc84aa380000006c0050c101cffffc84
  | 1, 8 => 0x5081c1cfa3937bfebfffffff9000ffb939cff3ffe005c6fff0000000
  | 1, 9 => 0x4803ffafe83ffaa28000feb939cccb13ffaa38000aff8000ffff3e0
  | 1, 10 => 0xee393e0eeb93fcaa2ec001146c63c83139c50c101baa2efffefb9000
  | 1, 11 => 0xaffeffffff9084eff93fffeb93ffafe83ff000037bcdf139caa2837b
  | 1, 12 => 0xefb939c00003fffff93ffefbf3fffff939cfa3ffff0006c84af3e080
  | 1, 13 => 0xaf3efe4efbf3fcaff83ff50c1c00320ec63af3e3fb0006ffffffffff
  | 1, 14 => 0xccb1084af3e3ff5017c00eeb939cffff3e0eeb93fcaf3e080febff9c
  | 1, 15 => 0xccb13ff5001c1bfff937bfff9084882039caf38000334ec001146c63
  | 2, 0 => 0x5c6fff05c6fffccb139f0146c63ae383801006c00affe3e4feb9000
  | 2, 1 => 0xff3f3e00000c1f1040c03ff3fffbea3f000aa28000fffffe0aa28318
  | 2, 2 => 0xfffff7bffff3fbff39000ffbfffcaf38000ddf7f9cffff3fc00c001f
  | 2, 3 => 0xaf3e3e050c1c04aa28360fa3f0000140063af3e3e0ccb7fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 287 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 287 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 287 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 287 then wireAt i else 0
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
  | 4 => 21
  | 5 => 298
  | 6 => 228
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee71f593dea3944acb1833e3ba9067cea54986f9842b1590825e50158033c3677965c2a675080ee474ee2be66d7ea8175fb60cbd4ca12f3a3e6b793b31f9c4c83073896a28251d3626a10f29219632681b6a86fd
  | 5, 0 => 0x3a63ed503a053c98395f422e3955af80392ef46238a1b82a37cf49d036fb77fa3651d65b35be991a35788ad13505427434ff1521324fbdff30ead967300049142fb5a0612fac42852f6d269a2f349eed2f298d022f0e75e22ed5ee35285a2086267a9b72266b80a725a393fb255aeae32432148e231217162119b7321ef1044d1dfaa2761c4a1dc11c37a5991c168bed1be0366f1a78c2ae16d8fd2116917cd515fffa9415cdbd0015375a8e14ab472f13640794130556dc12ef3b0b11defc6011ac7d341034f2250fd6416d0e04d9af0d64d7280a809d650780592905a47534050d8bc204d972d2031b255302676ef6025fb025019cd65a0060053e000d6ce7
  | 5, 1 => 0x66ad316e6621603a653667d864cc808663418e25621aebcc61c1332d61bc3b146175cc70601049855ffc3f905e30ce805dd21dc85d9b48db5b9aebdd594ea65258eff59a569193205632e26856161da155d9794755d90bb55507004654a84f8e53ef87fb53c8ccdd5352c4cd533cb97e51a634f35061941f504427884f06f9aa4edcd8594ec4511f4ea848f24e2f9c214dbfa11d4bbde09749dc98d448e61277485bdd2147fd2c6945f80ba5458ec005449fb9714441741443e2c35c43c1fa8a433af87343039db142f70c72426b12b7424ba1fa41fba8d241fb7eb641d7980d41976ddc40fdbce5403d6c763fb159173faeb5c83e4935653e34dade3b6fda0e
  | 5, 2 => 0xa02df9dda0073ebf9f35ba289db7f1b39cf060489be350329aa1fb479a69739a97e650a697b55c879731bf2296abeb349665d5d196474cb695dcf76095d77efe9590cc3f947836629453641293fa0fbe9158140991300540908fbf909003ac318c7bde588c77ce8a8c51136c8b8202478b5bd9fd88f189aa8801feaa87e2fc8586d7bfa8864280638557f36683d294ec8183d4ce8123b7b37e98dc417e4549697dc5d77b7d1db9a07cef49667bf412437b69c6d27af1836b78c5b305784a90927803523e76cd8ca073388c677260097171f3a925703b1db0702e423c6dedc7766d7753a86d14357c6b76af486a8c67ad6a13d5ed690b0e82683de6f066ad7399
  | 5, 3 => 0xdd9ffb45dd18491ddcce3172dc89f24adb1606f1d9585539d5c70cecd56418a1d53d5d83d50897c9d4bca2d4d4a9e711d4063ec3d3ac8ce1d32a41d6d31ac599d1fb2e97d1e1cc3ecd75dd0ecd4fc079cbc1de76c9ca4074c96b8fbcc965a32dc918061fc7ef603cc7a838b4c6d1cdc9c4837affc480cbb4c4221afcc29f156cc1c667cdc1b1fd1cc13a546ebef201e8be5969afbde014a8bd51bdd5bd38c873bc3f63ebbac009afba3bce57b6ed90fcb673a5c7b625bc6eb51b53eeb3f20d61b390b1ceb3049e6fb2ebe57bb2515aaab1de1662b12a3107af7648c1aa48019aaa0285e1a9a3d529a892afa2a7ee708ea63beb6ea50cae9ea4353d8fa4086f5d
  | 5, 4 => 0xffcf23b0ffaad520ff50bfabfcde5778fcd82fbafbb4baa3fb6b020efb4d05b9fb19ee34fa9d8213fa4eae5cf97b3602f95f57e3f902ff5cf89089aef68c5e80f62dadc8f4bd66c2f35d6f3df1ec9697f1d733dff15e3fc4f1258005ef8b5b15ed93737ded681b49ec24d236ec18f85dea7f9f28e9954b31e8bab34ee893f830e85c0296e8354778e7fe8f50e7e92923e6e06d29e66c40bfe3b33c7fe335c3d3dfdd0702de21088c
  | 6, 0 => 0x3a26d96d39c39dbf399ca66b393df5b338a7ae2637d9ef16367fbd9436487f01358d480d3505427434e41ba7343d686b33054d3b32ebfd3a327c7d04327939dc31a0703c3191ecb130ead9672f8f29322e2278742dc3c7bc2d299f7e2b5fa7332b3219212ae9efc328938e01285a2086270d52a326460bbe25a9ce3524ef50451fa5db851f691af11ddbc15e1da82f8a1c168bed1bde04401acbddc71a81b71a195f74301886e88916d8fd21163e719b14afa1aa13fb8a60121598db1204503610f573250b8b0e640afefb0509449fd608f8b39005cb228a05b71bd005304ddc052795b203b7da4a03b5e5e901fcf090019f10840112603d0030e67c000d6ce7
  | 6, 1 => 0x8c7e9ded8b14505d8af98e908ac5c83f88fa7fb3848fb5f98448b87d81357f027f43bf1d7e8c62627dffc10e7d1812c87a1ea62279bff56a799e7086794d8385780b1a1277e3282076ade485761bee36747577fd744bcd4e7445d9ac704f405f6e66862c6b8d93ca6888f6dc6711cf2a66c80b756685bbcb653667d8648c8d7361bc536d5f542ded5f3e9b105e540abd5a663c1157c98046523d81b051b16e5150d3b5b04ec4511f4e47719d4e2ffb6d4e2f9c214d74c1dd4ada33d34a9ddf6a4a6a4d964a501a0d499f19ae494068f648cb8ba9473ecbde45f80ba5441354f343693baa433af87343008fa741fba8d241b0659940bda86c3f7c887d3bb05efd
  | 6, 2 => 0xdea8d90cde3cdcf9dd59c1a7d8b6a7a5d7e10fc0d6f5bc3ed5fe33e3d56418a1d53d5d83d3b21256d3798aa9d210ff83d1df93b0d1ac01dccdf06ea1cc9e836fcc3269eecc003137c99fd69fc7d0788ec7ac3e4dc7a5af52c771c7d6c73718d2c72d62cfc50133acc2be4c71c1b1fd1cbe752266be12207ebcaa5343b673a5c7b4d3ee5bb479dde1b350410cb273cd67b1b6a2f1b12a3107b0b46aecaaf8f5a6a980142ba6e0c42ea6821376a6762fcaa52ef9e6a4d17b18a3491945a05639b79ff788ff9fbd8aa89fbcd9fb9f9a15b99e7bf3929dbc80f79ad404d699574d21987c09cd96abeb34938a29819360afdc927e6e7c913005408e72be008cff9f0a
  | 6, 3 => 0xfe6ffb15fd0694b5fcde5778fbdcfa7dfb7e49c5fb534a36fb439ac1fb2e9981fad67edcf2500e80f204cb47f10fecfaf0f135e9f0bdfbf4ee9d9b13ee3f4a8eee1b43fded681b49ed5c34eaed28a316ec04c4abea7f9f28e97b344ee8865fd0e822043fe708ad03e6a9fc4be6804f56e66f4d47e595bf03e5537acfe335c3d3e054aec2e02f146adff5a6efdf84c6ec
  | 7, 0 => 0xe8865fd0d3b21256b479dde1938a29818cff9f0a66c80b7536487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21040400c910000300404008010100310404000210000018400000a10100028400000e10000104400000610100100404000210100210400000000000314400000e101803008070080201000000064041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc020000000020
  | 5, 0 => 0x206262a82631a0f710e65358b504294850731481
  | 5, 1 => 0x6b0f4a1010998c6420c1849ae7b0863a28d90672
  | 5, 2 => 0x905862b0216b02b9b58b3342e3042159e0f948c9
  | 5, 3 => 0x5bc263b904584cd620ee235930c5c48408f4194d
  | 5, 4 => 0x29c920d10e354eb818a7318c195649091a60a0b0
  | 5, 5 => 0x5acaa91a08744c60067509c2661a0f594b509992
  | 5, 6 => 0x819f530230886090d4c583d61a9a136b0c10bd06
  | 5, 7 => 0x88169344c63342c694a10a168538902ad6143593
  | 5, 8 => 0x290a44b8955816a318a1814206b58c29d71305c5
  | 5, 9 => 0x1613192b91994
  | 6, 0 => 0x31829304264382130506341e1098e13558a084c1
  | 6, 1 => 0x31dc4898c1098268194f084c6710218ccc630427
  | 6, 2 => 0x3194132e0f304c6318c14d5c4304250982108426
  | 6, 3 => 0x506a5304c659821710c6334c1304c1094d00bc26
  | 6, 4 => 0x419713188b0b8952a02d618c55842809826318c6
  | 6, 5 => 0x31c264d426318210a6210c0cd3198608426304c1
  | 6, 6 => 0x618c630421a1a4130429304c63358a30501098c6
  | 6, 7 => 0x898cd
  | 7, 0 => 0x63182608421
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 236 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 236 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_784 : ∀ i, 784 ≤ i → i < 789 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 784 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 789 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))))) (range_split (range_split (range_split (range_split z5_400 (range_split z5_416 z5_432)) (range_split z5_448 (range_split z5_464 z5_480))) (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split z5_544 (range_split z5_560 z5_576)))) (range_split (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672))) (range_split (range_split z5_688 (range_split z5_704 z5_720)) (range_split (range_split z5_736 z5_752) (range_split z5_768 z5_784))))))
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 377 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 377 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (17, 1), (33, 1), (6, 4), (20, 4), (7, 5), (21, 5), (37, 5), (6, 38), (10, 8), (11, 9), (25, 9), (41, 9), (11, 43), (14, 12), (28, 12), (15, 13), (29, 13), (45, 13), (14, 46), (15, 47), (17, 16), (18, 16), (20, 16), (20, 52), (22, 54), (25, 24), (26, 24), (28, 24), (25, 57), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (33, 32), (34, 32), (34, 38), (35, 43), (37, 36), (39, 38), (39, 47), (41, 40), (42, 40), (41, 43), (41, 57), (42, 43), (42, 46), (45, 44), (45, 47), (45, 61), (49, 48), (50, 48), (49, 57), (50, 54), (51, 59), (53, 52), (53, 61), (55, 54), (55, 63), (58, 56), (58, 59), (58, 62)]
def r1sG : List Nat := [2, 3, 17, 33, 6, 20, 7, 21, 37, 6, 10, 11, 25, 41, 11, 14, 28, 15, 29, 45, 14, 15, 17, 18, 20, 20, 22, 25, 26, 28, 25, 27, 28, 29, 30, 31, 33, 34, 34, 35, 37, 39, 39, 41, 42, 41, 41, 42, 42, 45, 45, 45, 49, 50, 49, 50, 51, 53, 53, 55, 55, 58, 58, 58]
def r2sG : List Nat := [0, 1, 1, 1, 4, 4, 5, 5, 5, 38, 8, 9, 9, 9, 43, 12, 12, 13, 13, 13, 46, 47, 16, 16, 16, 52, 54, 24, 24, 24, 57, 59, 60, 61, 62, 63, 32, 32, 38, 43, 36, 38, 47, 40, 40, 43, 57, 43, 46, 44, 47, 61, 48, 48, 57, 54, 59, 52, 61, 54, 63, 56, 59, 62]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 25
  | 6 => 311
  | 7 => 335
  | 8 => 92
  | 9 => 10
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf3dbf82ff35b6350e584d79bda8da6f4c89da7a1bcdd7ac7ad7e64f299bd0b2a9614cb05750842b173c7dcaa7322960c71a1bea065ea5bd16390dafd5717d95056ea5bc756649cbf5384385c48898c1c41de24d337d43f3f2845e7ce220351b204674300
  | 6, 0 => 0x35bd9f70351c15f834cec1af3415488133e515f433b8548c32bbe85c32a1d4893209c3cc31f42f4d3168b0ef30402ca72f14e7322e4241a52d0004652c1780742c09f1bc2bd6c5d92b4534de2ae18e582a0ffc6129ab9b6f297a564b28c02fba28409ec427cd2690277272fa26f0854423a8b099239d20632380f939229012a620029f0f1d4a39ee1cf37ced1cbca1981bcdb3481bb82217186fe4ee1728dbcc159f50981557aae5152ba1c914ddffef12b27ea71244267711c0fa2b117367e410dbe3060f93841f0f86f3620f64de5c0f3b122a0df0c8940c9137920a7f4ee208376d5a07f5ad9a076383fb06f786ca062a606104526a780292891500cba12e
  | 6, 1 => 0x64ff6e8564b40bd36353297662cb058c6277f56560fb29e560d387656073e15b6030fe065fbe18ee5fa4174a5eeb080e5e8ad17a5df43f4a5cd7ff465cd31a215b3aecbf59bab10558ad792857b0af5255975e2d54d1368e5416029e53995ca55266338252378dbf51bb5a4c4f942bb74f0cf41e4ee701274e8931694e532f004b916a9b4b4341e04b40ef9d4a974e6b49d5045849c360a947d3e586477a5c0647795aad4648170144c2aa6544b1dc64439e5091437cd9ad436b24ae4335ba3141e3624a4134ac803fb9c1a73e599f8a3d80ef473c2b615a3a5aa82039c11df73975bb45393cc04c392f192237fdc8ef37cf8820371fff31371e5cce366c93df
  | 6, 2 => 0xa16a19eea0d67ccba067d7469fd364a59e0d9c229d81f1649b18378a9ac1330c99bd0b2a9735ab939734f52b96c69cfb946bf4a9943735df92a96043915be0cc911cda1490dcb85190d5346190071ee2900280a78f01c5668e917a048ca844928c4436be8c397a738bb231e98abef05a8a5f3b8c83ebc9b68390ac288240f211820455b080d5aebb8001c55c7ed7ad337ecd52bf7e5dc07f7dcbcf887da01d7a7c73d1eb7833020d7713974376c0e28976b7c5577681926e762bc9607629233f75982c3d7501b13774d433ae7443769a6fcd52b56edca11f6ebb2a3b6e740abf6dfbd0006ddce0c86d0c03d26c5c35cc68bf3fd56653a89c65bc40d06596e3d3
  | 6, 3 => 0xd14db1b7d13879a1d013e11fcfe014e9cf938c1acf6ca705cf19c4efcf01c1d8cd31eaefccb443ffcc75070bcc6862c7cbfcd28acb11b533c9be882fc8c2b0d5c6568818c5528dd4c3a85e1ec1c5a07dc072ccddc02f65e0bf75866dbf5f878ebedd1ea4bc803f73bc63a85abb46d493ba4015f4b9d72906b7e69520b7a8ead6b782874cb7796d1fb75f5d87b676a5d1b584ed3eb5165039b4c9a2bbb2aa4377b2a00218b27fcfc3b267fad9b0d9a06aafdeb335afd7e638afbc9e2faf890220aec75141adfccccfad42a63eac5695edaa9270aea8de6e08a8711726a7bb43cea5fbde1da59db4efa4553b8ca3c3714aa251e7d1a249dcd0a1ca3707a1bdb771
  | 6, 4 => 0xffa5d1a1ff45cb62fed1abd3fe6c20c9fdbe7b8dfd8ae1defd85aeebfd81df2cfc8c0245fc76ca2ffbb234b6f79b2936f66a10e9f53e9f67f4fcd8bdf46dc271f44d4fcef2eaf00df2d57ebff2aa959bf28f4d92f2839d4ef27e4684f2496695f142991eefebeb8aef294550ed8b8db4ebb11d6be7a1f8e8e705d5e9e6351756e51c8c33e4fa772de49fc397e408c330e23b221de0d0b47ddfbd6343df3a5559de167681dcf91cccdc83212ddac752aeda085af6d953ad12d91d18ebd91419ead87b6051d7543887d4678113d32dd03bd2f9945cd2f6bc70d258f266
  | 7, 0 => 0x309c568e30472c3730388b122f244e602f14e7322ea3657f2e32843f2d7eac952c75f9d82c13df762bc026802b410c012a81d2442a78f794291beca428e0de6527a28a29274b7370267f3683262eb20e24bc32c92344efdc21c06e8b21883b5720b45b682076b11e2059852f2014b8841fb075331f1d1a3c1de8e6291d9769031c6ef0421b39d7dd18f4153717970b63178afc101601a06e146907d913d3a4da136036f61314f17312442677123727b511ac345010ad27440d9034df0c4d96010b66943c0b1b6c470a5133e10a2c0fb608ece1130895d51908376d5a0825ce0e07a4425a072fbb65043d33b90405c082036514f101dd076b01bcd51601a5002c
  | 7, 1 => 0x62e8c25262b4f35b6272f84660fdff7e5fcd3a315f1e84675df835fb5df3faaf5cb715065b212d615b18ede05a69bac6595f3581589ceb6e583e54f35732b2ed55d43d0555852e0a5521628e5491a36654566bc650fcb6f24f2cf1304ed927454dc1872e4cfebf194cc68be54cc2b43e4bf9df2a4831cd7b46cfadf845f4fb8345e84e6544bf311f4477af8f43e3fd0e411f083940b04b793f36e8fe3e435d163df0cf353de6cc3b3d5db2783cdf0a483bc75aa43a57310838615262383f3d5c3805db1037fdc8ef3734a7b8371fff3136c90eb03659bcd535bd9f70348ee9a333e033d933df7b7b33dcc8ea33641e9c3326806b32ce36b232a1d489327f1b88
  | 7, 2 => 0x960f766f9553881e9415a14792c0135a8fe691558fe0cb3f8ed3aa658ecc8e8d8db72a9c8d9ceb668cf0f1608c040a918b6866ad8b047cde8ae267d8896e521089274b7787db7956870c485c865f7def86453eb985b1d8b385a999328321cbd682e10d7781a8695b80d5aebb8001c55c7fcff3f47f8349fe7e9f37be7e5db9427e396bd87bde17317b11ecbf7a1e93ab79e9aa4579b5a2317920175378db4aa877e1c317773f4b9076bbf7e376af784d7697510f7630d8f87588598474fb6bb7736c3eab710533a270f394566ffd81ad6ff02cf26ea9753c6c873f416bb38dc86ad125e16951e5e66739e711656433ed6555e60364857a946431eee8632c3492
  | 7, 3 => 0xc3e5b604c3a85e1ec39b87c4c397b805c27345b9c0df4715c091d8acbf52f044bf0a5808bd60ebc6bcfe4169bc9c91b5bc885194bbf2c6b6bb6e382eba11faf3b96455b7b8fe78c3b85f3f6eb7e69520b7a8f6efb7a8ead6b51ecd12b4c9a2bbb4aca29eb2a00218b24de503b104e717b0ff93c3b0264eefafc692dbafb26a88af2bc6ccae1f5e05ade7f4b2ad9e6328aca9a076ab1d5ce9aa9270aeaa2e0ea5a9c34916a8de6e08a8dc245ca7c76660a7752a14a721479da7070867a6be957da5f68110a555cad0a37fcfb9a34690bea1ff3317a0ed920da0cb8f379d3df8079c874a759c3918189b80288b9b6f9ad19b2dfeaf9b268e799a1dc36297e2ad7a
  | 7, 4 => 0xf58ea2fff5332badf3f65f4df3b02e20f1ff1beaf115b5b9eed60893edf00c4ced64f41dec519efdec1d97a3ebb11d6beb6db66eeac34fe0ea5edef2ea26feb8e9e6aa71e9a37503e8cf8ba4e843adcfe7d6a0e5e6ac88bce43cc951e2b7708de054a0c7dfaf7864df0bc77bdda401bbdd8c3591dbf16ad7db1636c6da6a175ada07a48ed99c40dfd971c8c6d8c85780d69eb6ddd40806fed3af67b4d2f9945cd2b37aa2d2a6016ad24558f5d1452ac2d100f577d0941b5ecf938c1acf16e621ce84e14cce0a5812cdb5173bcc32d0cfcb11b533c8b6bf16c87c4895c7fa49fcc77e847ec77768a6c7700760c6c0cb5cc6be7919c664df07c6568818c532c1fd
  | 7, 5 => 0xff635442ff46578cfe6c20c9fde451f8fdb34b4efd25f2d7fc4661ddfc0d22e2fb7f4ed8fb70adb3fb3e6e67fb31eed1fac5c53bfa5536aff8f4ab41
  | 8, 0 => 0xb1f1f8aeb1838f47ae1f5e05ab4015eaa8fc3611a5c5513da45e67e1a32013a5a0c6aa12a039bc459deb9d439c31e4e49914f27f95cb9afe909436918e6a852086ac8c4884135e9580d29a3980c37e987ac3e108742c1b0373be14ec6cd46e566bee9c076a75398c679b211f644d15205e0c87405b8a9b5458bcfd2355e7a0d64f85907a4cfebf194b97d5bd4a026ac84937a4af3f643da43f1911403ce83b323c5cd09133641e9c30472c3730452eee2b7a0cc62aa9504822f2b3901ec41a3a1d291e511b9b06e31a3039c41804d3f116ed244d140ddc3212d88d170d2c2e290c11c00d0b5e54bb0a5133e10a4a180905c078cc0545f51c0406a80e01dd076b
  | 8, 1 => 0xfb7f4ed8f9db42bef75ba0adf6b22f67f2bcd50cf071128be95ac8b5e7311744e6527f1ce64eaf5de5685c65db4ac3add696775cd6494dafd41a74ead2b37aa2cddc3d11ca93785dc87c4895c77768a6c33bcbb0c2d474bfc169a7a0c165d7e1bab4727aba11faf3b8db3bf4b4659c05
  | 9, 0 => 0xee12c54de5f2c308d43a869f8f8b65ae4e31041e46d957713e51fe3b358f846f26bd9f66196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000fafa5050fafa00005555555500000000ffff0000ffff0000ff00ff00ff00ff00ccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0f
  | 0, 1 => 0xff55ff55ffaaffaaf0f0f0f0f0f0f0f055555555aaaaaaaaaaaaaaaafafafafa05050505fffffffffa50fa50fa50fa50555555555555555500000000ffffffff
  | 0, 2 => 0xff00ff00ff55ff55fafafafaf0f0f0f0ffff5555ffff0000ff55ff55ff00ff00fafafafafafafafa05050505fafafafaaaaaaaaaaaaaaaaa05af05af05af05af
  | 0, 3 => 0xf050f050f050f0500f050f050f050f05ff55ff55ff55ff55fafafafa05050505fa00fa00fafafafaafafafaf05050505fafafafa0000000050505050fafafafa
  | 0, 4 => 0xff05ff05ff05ff05ffff0505ffff0505ff05ff05ffffffffffffffff05050505f0f0f0f0fafafafaaaaaaaaa000000000505050505050505ff55ff5500000000
  | 0, 5 => 0xf0f0f0f05050505ffff0505ffff0000ff00ff00ff05ff05ff55ff55ffffffffffaaffaa00000000ff00ff00ffffffffff00ff00fffafffa00000000fafafafa
  | 0, 6 => 0xff55ff55aa00aa00fffffffffafafafaffff0000ffff05050000000055555555ff00ff00ffaaffaaaaaaaaaaffffffff00000000aaaaaaaa00ff00ff00550055
  | 0, 7 => 0xff05ff05ff00ff00ff00ff00aaaaaaaaffffffffaaaaaaaaf0f05050f0f00000ffaaffaaffffffff5050505050505050faf0faf0fafafafaaa00aa00aaaaaaaa
  | 0, 8 => 0xff05ff05ff0fff0fff00ff00f0f0f0f0050505050f0f0f0f50505050f0f0f0f0555555555050505055555555ffffffff00aa00aa00ff00ffff05ff0500000000
  | 0, 9 => 0xaa00aaffffffffffffffff55555555fafafafafffffffffffffffff0f0f0f0f0f0f0f050505050afafafafaaaaaaaaaaaaaaaaa0a0a0a0000000000f0f0f0f
  | 0, 10 => 0xff55ff55ff50ff50ff55ff55f050f050aaaaaaaaafafafaf0000aaaa0000fffff0f0f0f0fffffffffff0fff000000000a0a0a0a0aaaaaaaaff00ff00ff0fff0f
  | 0, 11 => 0xf5f5f5f5f5f5f5f5fff0fff0fffffffff5f5f5f5f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f500000000000000000505050555ff55ff555555550505050500000000
  | 0, 12 => 0xfafafafaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80cc8234a1c202224142033208c28406086805085c70202a1019604054395284c1284064c1015080c11124a1050222214384042482841e3810d5080c10c16a10502122143830c082a8406080805
  | 5, 0, 1 => 0x432281115086c11116a1c1860425420332086284322810950e54e9304a1019c044542031c080a84326c1115
  | 6, 0, 0 => 0x8ad50e0445822926088a86089c70222219303260888860e1128e0445821d042400860e1050e042583842e38109648101822285820346091086080c10942218004063810d50e110021201821d3e0888860e10e822279821d26641096
  | 6, 0, 1 => 0x88070212218203048803460e11393042582331c0993160e9818244858213360888860e10e930415820e0445808608a918222218203044578860eb818e044583845a4c11160e11513042583a606088a1648101824485822c1c088886
  | 6, 0, 2 => 0x874999044582130445c0860e1018234459e84060912160e541bc044592044e088a160e11d8e04e1838454088ba608e41117021922606381116080c70244a183846e3811160e10a0212019b04060888b60ed4193044582291c088886
  | 6, 0, 3 => 0xe10b8e0445822a1c088a860e1018234898225323811160e11f93044583a64e088a16080cc8222a1820304450886080c70202d18384060992160e110022201820304445a16080c9826421820346088a86080cb190425823e1c088886
  | 6, 0, 4 => 0x80c98284218384064c1436080c70284d1823304440086085070212218203048908860e1153904458395060848060e107021305838480381116087411100218384064c10560e1050e044582031c0993164c0cc822285820326099226
  | 6, 0, 5 => 0xe1230e0445821d0425d0860880702222183845458111608a811142218395283810967a1018245158384544c1226080d18264c5822a260990860e101828485822a042400860874c8e0425838440084ba608381381221820304262086
  | 6, 0, 6 => 0xe11493044583ae06088a160e11013042583845a3811164810193042583840445c006089c11142218a831c08488608a470222a193031c0888860e1139304898203044628860e1238223158384280888060894982222d822a1c099316
  | 6, 0, 7 => 0xe54182220183841c088c160e10e821285822a26641116080c11142a1838428084ba60e101829285821d26084886080c98218218384063810d60e981930425820326099286086c70222218203260a4886080c9990415820332088c86
  | 6, 0, 8 => 0x80e5821221839528381116080c70222058384064c1186080c98244d1821d323811160e1100222e98203044620860e1070264e18384064c14a6089c9990445922606088a160850702222183b5063811167a1018e0405838406084af6
  | 6, 0, 9 => 0x8a810974219204064c1116080c98212218a831c088886085c70244d182031c080a260e1200222858203260848b6080cb0244d1820e0489c0860e5418212e9a604066410960e11f8e0445821d0445d0860e10a1304258384064c11a6
  | 6, 0, 10 => 0xe1152304458233260888860e1018222bd820326086286080c11116a182171c0848860e10e82228582032c0848860e541930425838428088ba608749822221a70406082806481019304898384404c1116080e68222a1820346099086
  | 6, 0, 11 => 0xe10a1304458203960888860e10b822201838406084c560e1148e04458384a04c11166c101990425a70428381056001018e04054384266c111608a898212219303044508860e98193048983841c084cf69c1018e04c982251c0888b6
  | 6, 0, 12 => 0x94950e0445823b1c09c08608a8111742183a64e4c11160e1019304c98203260888b608cc7021221820332084a16080c982a221822a323811160e1138212858007082810950e5418222e992044e4c1116080c13200c582031c099286
  | 6, 0, 13 => 0xe5419304458203a6088a860e123960445820304c90886080cb02222d8384a0381096080c98244218384284c1056080c70244d19e842e381226080c982442da71506381056089cc8e0445820326084a864c0c999044583953a381096
  | 6, 0, 14 => 0x6c101990445838454088a16481018e04458384544c1326080c702122d8384540848060e10702233d838406082a1608a9c8222218203260828860e0c702135183847e088a16085c7022221838466088806080cb022221838406091216
  | 6, 0, 15 => 0xe1101f04258384ac381096091870222219b04066412260e11382228582032664132608a8b022221800708281115481018e04898227260888860e10193055583844a4c111608a89824421838406088c560e1098a04258395064c1056
  | 6, 1, 0 => 0x481018223619e84060a1006481018212858203320912160e54e8e044583843638111608088b8002183844e0912160874f8212219204066411160e10e8212798384ae381096080d1821221820332088a167a1018e043583ae064c1116
  | 6, 1, 1 => 0x8a898222a1822526641116080cc82231583a64e3811160e1238e044582031c0888b60e0c702235183a606084a1608b0702122192044e3811164898193044582032609128608cd18222218203266414260838111b221822926088886
  | 6, 1, 2 => 0xe1150212e98384407c11160e12b0e044583846e3810960e1160222018384804c11160e101829485838426281116089cc8222858203260993160e10b930445820332088da6080c70212a19303323811160e1018e0405820e04c9c086
  | 6, 1, 3 => 0x384ae3811169810182222d839506f01096080d18222218384068c13260e1018234859e8454381226
  | 7, 0, 0 => 0xe1018e0489a38708747021215de87080c70212e1019304c888877a1c2032c09138406088890021c024080c11142c003840658109608aa98e044443800e10e9304458384077070222f30203a60888870e101db1c084b87080c70222d1de87085c70222e1c203260888b7
  | 7, 0, 1 => 0x481c2031c088b8708a89822221de84065870244ef4203266411170e1280e044643bd0e10e8e0445c2031c0990862ed8384063812270e101931c099387080c9822215c0074c0c11142c1018e04c88b17080c98e04445b87080cb022221c384064c12210ef420326381227
  | 7, 0, 2 => 0x98101930444438708747022221c203266411116e1c203263814277a101822200438708a870222c5c2031c0990910e1c203ba381097080cb0e04444387080c7024485c004064cc8212c027040638105608ed50e044443b60e101990445c004063811150c101931c091087
  | 7, 0, 3 => 0xe1150e04444b800e1019304898203266411144ed820332381117001019304c84307080ed8e0445d204064c11142e00203042400860e1198e044443bd080c1114401c384066411142e115131c088887981c20304450b84bca87022221c384064e98222e1019332088887
  | 7, 0, 4 => 0xe101cd1c088b800e10193041583843a8070212e002031c0993160e1018e0446d38708747022215c007085c70222c1018e050848870e1018e04261b87080c7022315c384064c11150e00384065811160e101826444038708a87021221c00406088a110c1c20304450d87
  | 7, 0, 5 => 0x80c11112e84387087498e0425c384063811116e101931c088a8708a870222e04387080e98e0425e604063810910e101991c088897001c22a26088b3d080c7026421c203044510010e1019632088a27080cc8e04450b87080e9822321c3844e3811142e1d30326088a17
  | 7, 0, 6 => 0x981c203260a4b800e1150e04258004064cc8244c003843a7c1096080c702644513807a101824401800708cc70222cd838406088a17080c98222218b8406381322221c384077470222ef4384543811176c10193044443800e1139304459e87080c7020ae1c20304461007
  | 7, 0, 7 => 0xe101932c0913cc7a1018e0489c3843a8070222e9038406088a17080c70223084387080c702230dc384060888942e1c20326088c87981c2501c088b84063810910d1c203260888910ef4203323811170e101932c088b84064c1114221c0040658c8222c1c20346088887
  | 7, 0, 8 => 0xf42031c0a1324080c7022285c384065870212e1c21d26381117001150222004300083811170218384060888068e101991c088887001018212e843040664702222dc203463811110e1c22a1c088a27080c70212218b8708741111201c22a1c0991110e0020332381096
  | 7, 0, 9 => 0x80c99632088b8406381119221c3a6063811142ef438406088a17001c20346088b0407349822221c384064cc8212f3838406381057981c20326084bbd080c9822221c384060888062e1c2031c088a870e1100e04444b84663811110c5c384063810990ef438406084807
  | 7, 0, 10 => 0x80c9991c084b87080c9826421db3d080c70244e1018e044443470e1018212004387080c70264d1c384064c13222e1c22aa6381117001c20304250b4c08a87022221c024080c98222c0020326084886001c21d3e088b4c0e101d30445de84063812268e10e8e04444887
  | 7, 0, 11 => 0x1018222e84307080c1090a01c384283811112e1c203044512170e1018e04c98b84064c1114421de84063810910ed82031c088887080c7022289a387080c1221201c00708b070222c1c203be3810570e10182228443800e1138e044580074c0c98222c003843a084806
  | 7, 0, 12 => 0xe12f2a1c088b8708507021215c03d080c98244c0021d1c084886013020332088b04068c11110c5c384064c7020ae1c2031c099097080cb02228843b60e101930425c007088070212c1018e044508870e11daa1c088bcc0e10e8e0425c2031c0910862e101931c099087
  | 7, 0, 13 => 0x80c702121443800e1018222858384064cc8244e10193a6088887981c20326091387080c9822361c007080c98264c1ca831c0888977a1c20304880380080c982222d8384064c10942e1150e04444317080c702442443ce080c70222d1e707080c10900e1c22a26381117
  | 7, 0, 14 => 0x7a1c2031c0993800e10a0e04258203260888850e002032c088886080c132220043800e101824485822a1c0888910e0020326091086001c21d04440300080c70244d19e87080c10974e1c2032c6411170e113931c088b807a101960489a607080cb0222e1c20304451457
  | 7, 0, 15 => 0x80c70223444380481018e04459e84063812210e1c2030425d08700115130444434e080c7021221c384060888500e1c203be088a170e101930445a3800e1019305099b07080c70292e1c22a1c088b87080e68e04444387080cc8e0425c39506381090aef42031c088887
  | 7, 1, 0 => 0x10e8e04444307085c70222d1c0074c0c70222cf438406381427001c20304462b0708a81110021c384063813222f30203266411177a1c20326084bb60e101930445c3841c088b810e003843a084ba6001c2201c088b4c0e10e8e0445c036080cc8222c101d31c084887
  | 7, 1, 1 => 0x1150e042443240e101930445c007080c98292c1c203260848870e1018e0425a384077c7021221c004663811110c0020332088a16080c70222884387080c1090ae9e707080c11100ef422a1c0888876c1c2032609138708507022215c007089c11142c0039506381096
  | 7, 1, 2 => 0x8a8702228843a4080c98e0445c203263810910ef4384063814970e1019304242b872a0c7022215c007085070222c1c20346381117001c2501c088b0708a87026445db07080c70212e1c203260912177a1c2030445d3800e10e9304258004064c11150c1018e04442887
  | 7, 1, 3 => 0xe1139304450b87080e6930445c384064c111b4e1d30326381117001c21d0445d3000e101cb0425838406088ba10e1c2031c088d87080c9e032088bb6080c9990445e704063811110e002031c0888b6001c22a0444033d0e10e8e0425c384063815522e003841c088b86
  | 7, 1, 4 => 0x3d0e101960445c203be3811110e00203460888860e101822215d387080cb022315e60708a870222ef4384064c12270e10e8e042443800e1019304258203266411112e1018222004317080c702222143cc0e101990445c0072a0c70222c1019332088a17
  | 8, 0, 0 => 0x981c2031c088c88001c2031c0848877a1c2031c088a28001c2032c088a27001c2031c088a1700101931c0888877a1c2031c0888880e1019332381118001c2031c088b17001c20326088a2700f43840638109700d8384063811170e1018e04444858000022a1c088886001c20326088887001c2031c088b47
  | 8, 0, 1 => 0x1c203be381097001018e04c8888700002032664111600003843a3811160e101d31c0888880e101931c08889800f4384063812270e101931c088a180138384063810970000384065811160000384064c12266c1c203263811180e1018e04451088001c2031c084857001c2031c09109700003843a381096
  | 8, 0, 2 => 0x6d3038406381118001c203044448070e101961c088a28000038454381116001c203be3811170e101931c088a28981c2031c088c980e101931c088888001c203a638111701302031c088887013838406381117001c20326381097001c22a1c0888877a1c20326381118000020304440086001c2031c088857
  | 8, 0, 3 => 0x98f438406381118001c20304440087000038406088a160000203260888860000384060848060e1018e04c88888001c203266411170130384064c1117001c2031c088c8700f438406088807001018e04444887001c2032c381117001c20326381227981c2031c088898001018e04444317000020332381116
  | 8, 0, 4 => 0x1c203260888976cf438406381118001c20326088a17001018e044510877a1c2031c088b48981c2031c088a28001c2031c09911700d8384064c1117981c2031c08888800002031c08488600f42031c088a27001c20304444ba701303840638109700f42031c088887001c20304451007001019332381117
  | 8, 0, 5 => 0x384064c1096001c21d1c088897001c2031c088c970e1018e0444488800f4384064c111700101d31c0888870e1018e04444318001c203323811170001e8406381226000038406084ba67a1c2031c088898001c2031c088c27
  | 9, 0, 0 => 0x4063811110d3038406381117001c20304440307080c98e0445c384063811144e1c2031c088887001c2031c084b3d0e1018e0445c007080c98222c1c2031c088897
  | 10, 0, 0 => 0x38406381116
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffffff0000821081f50000fef4510a4e0a1906000000000fff0000fffc510a4e00ff80ff83ffc00f9a196ec94b2ce531f5e6f953799a739e1f1f8f0d8c07c0f
  | 0, 1 => 0xe0aff86ff87ffcc61e0e070f273f83f0e0a1906ac86658c61f5e6f9fef7ffbfee0a1906ffff7def7000e680fef3ffa30e0a19065379186310000000ffff7def7
  | 0, 2 => 0xe00ff80fffbffe311f5e6f9f273fa3f8fff1906fffc510a4e0aff86ff83ffc001f5e6f9fef7ffbfee0a1906fef77daf61f5e6f9ac86e79cefff197f010c005cf
  | 0, 3 => 0xe000f273f8230e0a1f860d8807c01e0aff86fffbffe311f5e6f9010882509000e680fef7ffaf6fffffff0108825091f5e6f90000821080000000fef77daf6
  | 0, 4 => 0xe0aff86ff8bffc01fff1906fffc514a5e0aff86ffffffef7fffffff0108825091e0e070fef7fdbf61f5e6f9000082108e0a1906010800401e0aff86000082000
  | 0, 5 => 0xe1f1f8f010802409fff1906fffc510a4e00ff80ff8bffc01e0aff86ffffffef7ff5fff9000082108e00ff80ffffffef7e00ff80fff7ffef60000000fef77daf6
  | 0, 6 => 0xe0aff86ac82e7800ffffffffef7ffbfefff0000fffc514a50000000537918631e00ff80ff87ffcc61f5e6f9fffffffff0000000ac86658c61ff007f007800339
  | 0, 7 => 0xe0aff86ff83ffc00e00ff80ac86e78c6fffffffac86e79ce1e00000f270500a0ff5fff9fffffffff00000005271182301e0e6f0fef7ffbf6000e680ac86e78c6
  | 0, 8 => 0xe0aff86ff8fffc07e00ff80f273fa2f0e0a19060d8c05c070000000f273782f0e0a1906527118230e0a1906ffff7def71f50079007c003ffe0aff86000082000
  | 0, 9 => 0x1f50079ffff7dffffffffff53799a7391f5e6f9fffffffffffffffff273fa3f81e0e070527198330fffffffac86e79ce1f5e6f9a002e21c800000000d8c05c07
  | 0, 10 => 0xe0aff86fff3ffe30e0aff86f273fa2301f5e6f9ad8ee7dcf000e6f90003aef5b1e0e070fffffdff7fe0fff00000821001e0e070ac86e59c6e00ff80ff8fffc07
  | 0, 11 => 0xfeaf976f37bf87f1fe0fff0ffffffff7feaf976f273f83f01e0e070f37bf87f1feaf9760000801000000000010800401fff197f537918739e0a1906000000000
  | 0, 12 => 0x1f5e6f9ac86e79ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffc6304200dfcb434fc6100200aab31b7506100200fff8400fffc00000f54ffc8ff83ffc00d985a6cc84304200554ce48af9e1c4316170f8b0f9c07c0f
  | 0, 1 => 0xfffffffffe3fffce9e8f074f063f83f0aab31b75061e3bce554ce48ac02ff9fe2030183039cfbdffdfcfe7cfc63ffa30aab31b753fd186310000000039cfbdff
  | 0, 2 => 0xf54ffc8ff9fffc31dfcfe7cfc63fc3f0fffb5b7fffd00200fffffffffe3ffe00dfcfe7cfc63ffbfe20301830000fb9fe554ce48ac02e79ce2030183039c005cf
  | 0, 3 => 0x9e8f074f063f82306170f8b0f9c07c01fffffffffffffe31dfcfe7cffff04601d54fe48fc03ff9fe757cfcbaf9e04401dfcfe7cfc63042008a830345061fbbfe
  | 0, 4 => 0xf57ffcbff9fffc01fff8583fffc00401f57ffcbff9fffdfffffffffffff046019e8f074f063fbbfe554ce48ac02040002030183039c00401ffffffffc6304200
  | 0, 5 => 0x6170f8b0f9c04401fff8583fffc00000f54ffc8ff9fffc01fffffffffffffffff54ffc8fc0304000f54ffc8ff9fffdfff54ffc8ff83ffdfe00000000000fb9fe
  | 0, 6 => 0xffffffffc63e7a00ffffffffc63ffbfefff8400fffc004010000000039c18431f54ffc8ff83ffdce554ce48af9effdff00000000000e39ce0ab0037007c00231
  | 0, 7 => 0xf57ffcbff83ffc00f54ffc8fc03e79ceffffffffc63e7bce9e8b034f06100200f54ffc8ff9fffdff8a83034506118230dfcfe7cfc63ffbfe554ce48ac02e79ce
  | 0, 8 => 0xf57ffcbff9fffc0ff54ffc8fc03fc1f02030183039c03c0f8a830345061f83f0aab31b7506118230aab31b753fdfbfff0000000001c001fff57ffcbfc0304000
  | 0, 9 => 0x39cfbdfffffffffffff1c631dfcfe7cfffffffffffffffffc63fc3f09e8f074f06318230757cfcbac02e79ce554ce48ac02e41c00000000039c03c0f
  | 0, 10 => 0xfffffffffe3ffe30ffffffffc63fc230554ce48af9ee7dcf0004a480002ffdff9e8f074f3fffbfffffcfffcfc6304200140c040a002e39cef54ffc8ff9fffc0f
  | 0, 11 => 0xbebf1f7f3fff87f1ffcfffcfffffffffbebf1f7f063f83f09e8f074f3fff87f1bebf1f7f063002000000000039c00401aab31b753fd186312030183000000000
  | 0, 12 => 0xdfcfe7cfc63e7bce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 97 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 97 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 97 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 47
  | 6 => 963
  | 7 => 1724
  | 8 => 494
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf93e7986f7ed0d09f17cf78bea6e3ee0e981e69be776916be067d8c0d8edccf3cf01c1d8ceacceadce2695bece0028f8c8b9c867ba6afa8ab7799edea92daa79a3c3714a97ebbadd937d81e2761661737458a9396cad6a4f60ec1a1e60dea1de5d24623f568511d154b10d0b4e1ceb3e4e013f024da2546044a1ebc33e209c813bf32ed93b4e702635a0515034c5f51634aec463264306421e49c3fa1cbb481915ac8f6e14c0372912e24bf310c3282908dbe5d306f786ca02c80657
  | 6, 0 => 0x10d003f710b94836102ccbfa0ff949ca0f67088f0f56ed810d6b98f20d6946af0d5ba9d30d187fce0d0749900d0155ae0d0130fb0ce01dd50cdc57650cad58580c87c0740c8288cb0c5a41cd0c4f5fe40bc672780ba2948a0b8dbacc0b72d2ac0b66308a0b28e5b40b1a72070b0d21120ad2fd930a9f03340a9ee94d0a532bb40a3937b30a0e84eb0a0661bb09659666091e134f08c2728d08493e250825ce0e0822e6db0751eef8072fbb65072c37f0070e6fe706b7ff04066fa55d05e5318a05a01b6105810d2f05627117056258410545f51c0540eaca052e5118040bb95c03e8e6e503c4769b028328fc026628df00ba76f80086d48300598859002f34f6
  | 6, 1 => 0x1e626a251e12eccd1e0182c21de8e6291dd482a11dd3c1c51db2dfcd1d5903701d4d125b1d3e38ae1ce15ce41cd06c621ca3f5ba1c5406471c3e678d1c1fcdf41b6e9d7c1ae729691a5a354a19e0fc1619c9bdd319b14b5719a461f219802c49195b635f18cb3b74182bc5e617fd48b117d80993176862f0174b436a16ff260a167c1b44163e59b0161696ff15e6266715d8ecb515bba50115a2625a157f8bc9156828e3152faee21519da2f14c0372914bded7d147a519d1477ff5a14100e5912f9a49a12c6e4b112b28ec112a05e9e129eaa62128d239a1280d9f312656b671202e40811f3b8e911dea56211d8c77811bc82c9118cffeb1161e45f111e0dc0
  | 6, 2 => 0x2db742102d7329192d7298372d6109ac2d5003d62d46e8002d188b872c7fc66f2c36a56e2be5191a2ae796e72aa5d51529aaf118295f6c282941b712292f2c2f28cfbd0728a656432884ead1281d536c27c12acf275a4bbc2746cb6d272b4f0727056fc926ff6e5d26c7c57f26bd9f66261e04cc25173126248689f72439809d23eea0a223e87d6423cb7d472399e7ab230bd26a229c386d22957187228932ab224d687c2237e90b21d85ffd21c1045c21bedcc121a142472197c512217b5016217967992168edf52118e80f2104769e20ea1fd620c78a7720b31a9d20b272242059852f201c965c1fec0c171f4529981f39906b1f232a691ec41a3a1e8136e5
  | 6, 3 => 0x3d400e7e3ce30a4b3ce1c2fc3cac4a073c6f50b43ae915a23abb4e0e3aa5591d3a9b4d9f3a953e0f3a308fdc397bae24396aa3ac394638a5392c23e739273caf38a9e980385f4f113856d05c38459a1e382efba537e084f937c0834f37186bc6366736423639f803362ac6ef36114e2135f6c8fa35dfa60535dd53c235dd39db3595e197357562c135646920355cafbf354cd57934d5829c34c9e30533dc131d33641e9c3315e05f32c738c7326a887e325beb01322fe3143218840431f64f92319220623129963b3123821830d1cc4e30bf5dbd30998f48305a587330472c37302988833005cad12f3c99512f0dcbd22e852e2f2e5295f42e1cf3aa2e0e2708
  | 6, 4 => 0x4d1069aa4d0be7164cc8945d4c9aecba4c42c72c4c25a70a4b97d5bd4b1491b74b1045804afed89d4aed0c104a9235c74a35116f4a21ebca4a1e41fd4a026ac849e6e6de49e11f4a4985cadc4938d51949267f3748facd014890a36f4831cd7b480ebcf047c7d7ba47bb02be47985e1d475cdada47402c4046fbf37746bb964846a682c14684bc8d4616232445b5f368458af7ee4516ee5f446c9038446607d3443556c6442ee5ee42f6dcb842ce425d42a2c3ee422a1c6e42186f0541e05d2d419260b7414f9dd340c468bd403b2eda403ab5183ffc3e0b3fb8a22b3f77f0773f25fd303f0115123ecf3bfa3ec4765c3eb266c33e900ba33df0cf353da3bbf5
  | 6, 5 => 0x5c70ee4c5c4e3df95bceb61e5b9ce1395acff8145a8c91175a4c1c605a3b12535a3722c35a270bd05a1cb8cf59df0e8559ba27ee5946bd3e5945d96158f0f54d58c833ae58bcfd23588e54645885388e583e54f35833681e57ec899257c70ba957c403915797b04b56ffc66a56bf59b4565b55415656c10d55f0f39b55df544f5599941455853e2455852e0a555fd2fd5521628e54e941a654d625c754b154c5549dbcb65491a366546d7cbd545025bf535ba3fa52dc833052989c4a525c729e52050baa50f1abaf508dfa6f505581b4502e59364f737b704f3dcbcc4f2cf1304ee23af04ed09ba44eab59b74ddfd0754dda88fb4d9d1caf4d808c9a4d763999
  | 6, 6 => 0x6ba26c6a6b537c756b4ea8cc6ad125e16ab641056aaedead6a9e298169ce5c3169904ec9690dd69368e92cd5688cabc767b08c1b679c31de675276d4670452c566e435f066bf861a668e8ec866676f3966276630661e033265f7c3de65de81cd65da52dc654da91d650a986e64d7174b64d6746264b9feb26493b3bf646a82c7646a7475644f85f56446e9c663d5a93163a93b1d632c349262fb0ac1626391dd620c3fce61d3c4c661b2a0d261706c206169177d611df6936114f4ce609962df60637a2a60349062602bb2d35ffdacb85fc62c505f970f755f8449c25f8219445f7f8f745f2ff75c5e53bcdb5d4069e95d3106b35d0931fc5d07d0b75c9c22a8
  | 6, 7 => 0x7dcaccc77d9bb0d17d8dfd717d4c5a757ccfe5507cce6d737c686d067c18e8087bcc9cb17ba7ec757b3832d67b03d6e77a84d9c07a0eec327a01450579e9aa4579e97fc779cf110c794db873794ca21f78b1fbae78371883782f5f227756480377555de37744a8b77718a89776f1f9cd7670aa4e764e960e75e88fc275bfb4c8754e6cf9752fb80b74391d8f74297a2b7385bc05736c3eab726f24de71f018e871e07b35714d09d07089f17370742856702b45056ff02cf26feb3aea6fd531076fc184336fbd01ca6ea9753c6e9901f66e130b706dce4add6dce3ec56d91f1d46d8afb726d86c94d6d47d8e26cf3eea36cf316cc6c2ac8f86c02b94b6bed1eae
  | 6, 8 => 0x907a67c890764af49070b4e69048e8fc8fc7fee08f785fd88f33932d8edc9b118e6a85208e4f303e8de7411a8d806d848d5c2ede8d44e9118d07c0d28cf0f1608c3b4e508baeae748baa55768b506d208af21be18ae267d88ab489338a0383b389fbf11a89793224896e521088931dff880549f086db31c7866f6ff486216ff3861c72c985f437a985b74f3085b6c12f84eda14584d98572849b9ccb83a070578378d484837725b183733716834227d882e10d77823172d881c118b3814b24a3811da4dd80c37e9880c1283c805b5aca7fefa2997fcff3f47f9400c77f55e90b7f4200177f31379d7f2652b77ee1d0987ea896857e89870e7e117cef7e00b278
  | 6, 9 => 0xa2dae8cfa282f945a276c6ada256f925a24b29a7a1ff3317a1c0af32a1266c3ea0a244789f6606e09ee922899eca218f9eb63d339ea165819e33c1db9db572879d154e8e9cf8d9929ce677719c9d873e9c8b5a5e9c82001a9c7b98ce9c2ffba09c1a54339bcc30249b80288b9b3c70fc9ad686ad9a3e1b859a144d6099f842c699eee23999dff3a199d7528499907649997f0c3e990c9b6b986a0d9097c16bca97a784889722d52296cce14296c3f57b962dcace960f766f960dcb2f95eb53bc95d7bec69550011095465bce94fdb5c594c2a78694bd687294abc926934bd96892a66548926edfb19260ffa492107b2f91ccdf569194207b90d1d668907a800e
  | 6, 10 => 0xb750a824b7304432b69afa88b66e56d2b629e40ab55442d2b541d441b4aca29eb4a9ad63b47a4a26b3bc0001b351646db33a43afb2366535b20f05ccb1d27a5ab17bf377b1745276b173dab4b15ac357b1136b13b0f511bdb0e5bad3b0a0fa40b0264eefafc5c62faf2cb8d1ae1f5e05ad7dbe51ad77ae59ad0fa9deacdf8047ac9ab39cab4015eaaa90f786aa6ee141aa6d9109aa5bf1bda9d70228a94c7350a8fc3611a8f0b295a8bbf721a87aa6aea8205880a79509f0a7544f55a71ca398a70aed3fa63ed9daa5f7db34a5cdba24a56c965aa5149e6ca4edaf5ea4dc7a19a4bac20fa3be2840a37fcfb9a36c1242a34690bea33eb44ba303ad69a2e03184
  | 6, 11 => 0xc7a33086c7807c51c75d2f9cc6c49b1bc6c0cb5cc6be7919c6ac92f2c67ac18ac540fea2c4a408b3c48b5772c483c407c47eb48fc4403d37c3d7ec20c3b07e0fc3a5fa49c3388c3ac2d474bfc2ae5dccc28fa8dec27345b9c24adc33c245606ac2353b46c2240c3dc2024609c1f9021ac1b47ffbc15c3671c125c4ecc1032bafc0f1c738c09477dbc084ac5cc01f09d8c01b919bc002d499bfea19b4bf27cfa1bee8ae2abe54910abe4bcbd9be3e1d0ebe2b307dbda9b333bd9b90f3bd60ebc6bcd946e0bccd274fbc62fb7dbc2067d6bbb8b856bb9ae24aba7e9e8eba170c41ba04a7adb9f439cab9cf4bfdb9653685b94c5989b8fe78c3b89a7f6cb88aac22
  | 6, 12 => 0xdbae8782db1636c6daaa77a1da720627da33ec9eda0ead81da07a48ed9f0008ad9d14657d9b58cbdd971c8c6d95622e0d8be031fd8bc0edfd89bee19d819ac24d8147a06d74e361cd727d851d634f9aed59a424bd4d7f838d43143b7d3af67b4d39bbef6d38160c6d348fa57d2d9ce45d2d87002d2cef16cd27d4fe6d24b0f3bd1af4a74d187d1b8d14b0ae1d09a93b8d0986654d0654d0ad0191fa6cfcdaf3bcfb4d044cf6f8294cf210986cf16e621cf14ac4bceca8b73ce8f34fcce84e14ccdd66c68cdbb4b9dcd897a35ccfa6c10cc2be02acbdf515ecb7e69fbca9899a8c9daa8f5c98bdb0dc91aa62bc90127c0c8f3c315c88df326c81169a6c7c050a8
  | 6, 13 => 0xef20a005eeeece9dee12c54dedb2dbf9ed83b0f8ed63a6e9ec0cf2dceb6db66eeb1f1373eafd6f8deaa079b6ea8e5a49ea2a9d4fea26feb8ea1b34f9e9f15e54e939aecce91269b7e90884eee8aa00ade897ea0de83b35f9e802210ee7c538c9e7772d12e7461857e6fe4294e6c85e33e6b2b8f8e6527f1ce64eaf5de5976b52e501e074e4c4500be48b600fe43cc951e3d2acebe3c8fcb0e33074bde28b1954e275c74ae26e94c0e22af621e1addaffe1a75da6e1110f56e0f364d0e0c18e5de08821eadfe7fdf1df58d4e5df0f079bdf05b09adefa508fdece92e4de31c73bddc84fe5ddb87facdd82b20add420921dd10cae8dcba4405dbf16ad7dbdf4ace
  | 6, 14 => 0xffb11508ffa94659ff075044fe9162b6fe53b86cfe4bff1dfddfd530fdaefc54fd8dd9d4fc64eb05fc0fcc09fbd8e446fbd0a017fb7f4ed8fb747051fb6d2ecffb577034faf320d2fa932d90fa7478a2fa5f5a14fa5536affa235787f9e50512f9a1258bf94acfaef93e7986f88d2cb9f86e0c57f84bf6eff7763b2bf757863df75720f9f6d11c85f697f449f60cf312f5aeb4b4f5167eacf5091498f4ca2b9bf443fab7f43f784ef3e9249bf3cd841df3c7c120f3b08b89f332daa1f307df27f2963213f27eee0ef1ffe820f1ff1beaf13d3e44f13955faf10016fff075ca45f01fab27effb7c2aeff48964efe632d7efe163bfefb8b958efb22faaef893b9e
  | 6, 15 => 0xfff239c3ffdc0995ffc21017
  | 7, 0 => 0x931d26309313f1d08cacfa108c6990308c4ca8c08b89cc70883b66b087d4564086df8bb083a96f10833cd28081475360810a57707cb813407a1618d07983db60750f5920749dc20072c37f006dc1cba06d133fa0694c235068338cf0674bcee064820340631fbd405eb878605ab6a7705a9a69e05810d2f057823330545f51c053850ae04f6bba004bfe65604b7811a049c90df0406a80e03f53a5403e863b503bf2a5503afd08103ad58cf03a7a7ad037430a90364cf8f0352ca94030d901a028e69c0028dbbd70265ec62025b30ce0259089302210919021f224601f69ec001d838ff0167dd2501608235015f40100150158400bcc88900ac236c001528ba
  | 7, 1 => 0x12354ac211c9fc59118cffeb10f945ef10c79138109959ad108dfb001088774010610168104031020fe584bb0fd8b3870fb391260fb172a50f97d2410f8e768b0f5896ee0f27162b0f232de10f1f5e220ee9a55c0ec37ec90e5f28150e24bfb60e22363c0e0866650e00d3cc0d91965d0d7874cc0d4b6ee40d0a77ec0cbb9b490cb2e1170cab5d3b0c4f5fe40c49c6420c11c00d0be15d200bc672780ba8a9e60ba68c640b97e4e20b70e1e80b5e54bb0b5d6d290b56d81a0b50bf8d0b4235b00b1c948a0b19df0c0accf95f0a9cd3050a6f545e0a51d1c70a4a18090a2c4ac90a2632930a01adfb09d144ce09bad191097f4255097017c9095537f90938f85a
  | 7, 2 => 0x1d1a31a91d173a331cfa04b71cceec901c6b1b891c54452b1c5406471b9b06e31b67bfdb1b2d95681af080381ac542801a939d131a5ef0931a5ed89d1a28899f19ed8ace19ed676819d6e25419ba77fe19814002196c97d4196926bf1968ee0f195e483818f4e10a18e4745918b26e2218a1f7771841fcd2181b10ba1804d3f117dc6b6817be5b52178afd721769b9701740cf13170b3dd3170706f516f3997516a13f0116890971165410291635ced615ca4a81159b4cde158e7f8e158342ca15613a26156013121530eee71517a7111515e26114f1b3e514b1065b138bc72e137d428a136786d4135843f71357233a1345c7c51300569312959de4123eee4e
  | 7, 3 => 0x26f735ea26e2372a26d54f2426bd9f6626bb68d426ac4a742692df36264982442633160c262615ab25fd7cc625a76a85259aed972561caf5255eaa502549209624fd744124c871bc249ba4b6244ffd9d23b85cbf23aa1339238476ae23715109236e490a234c64d622b0f35f21f5914321e86b0521e820aa21d3fb2b21ce3d8e214d3e85214b43a0212934402104769e20fa502420e5768320e1a6c420a269f0206d00e3204cfb9c204765261fcef5c61facd7a31f99a97f1f95d9c01f64e52f1f0fd3db1edb695f1ec41a3a1e2f7dc81e0807f01dca328c1dbd3e9c1db7b0c81dabda541da91cae1da3b7e81d9fe8291d7fe65b1d7a68e61d4144f21d3e38ae
  | 7, 4 => 0x308882493084b28a3037a380302a0ae32ff7ac792fecbbef2fd90f922fa8cbea2fa60ebd2f9ebf2b2f8e91a42f434f702efcf30c2eee210f2ea3201d2e95da382e7b65df2e1f778a2e1d68462e1add622e170da32ddbe4da2dcc0c652dba570b2db1ebec2d7be8992d5785fc2d4ca52a2d460c5f2cfd4cb22cf97cf32cbfb75d2ca5acfa2c7c6fca2c6407552c50c6a52baf11492b351a482b32ee6b2b3290202afbe5a92af1d2852ada82fe2ad101ba2aca669f2aa950482a71985b2a5af2ea2a20277c29fa197129e1a5d629d34d232989f1ec295f7d652930d59c290449ee28f2921028b7dffc2867abfb28288f9f27fa169d279971a1272a0b1f2726dd47
  | 7, 5 => 0x3967a2a238f9c63438df448338db74c438c12eb93893beba38867fdd386f850c3856d05c38367f4737f131a537ea07f737c61102379b233e378816d0371be0213709d18b370601cc3696434f36831daa36817d7636727dff363b47e73620a0303612463f35dd39db35d75d0c358f846f3582312935778841355a85df354cd579354c0f9d353ffe8935265444350939373502d30834fcf3ab34ea9d8534c6793b34aeaf243465f32b340c055d3408359e33f8b6f933b8069c339bda72338c9ad23349c52232dfb21b32d087a432ca5a40328aacd032887c6f324a76c931f34f6830e462f930e37c8130da716d30c9794130c5a98230b123c530a0a8cf308a37e0
  | 7, 6 => 0x423f8f0e4231ea03422a1c6e41e6977c41d2554b419fa1554192ea3d40fdf0b840fd5c8940fa20f940f9245d40eb971d409dfa874086105440765b4d40587af64046e1d34021c0f23ffc3e0b3fbcee743faa646c3f6527fd3f633f803f0906453ed3f7bd3e9d0e5c3e82aef03e6808933e51fe3b3e313e683e2a98cc3e1c72803e098a5f3e066e433de456ad3dd895033dbce0d53d964f053d739b503d6b71c53d67a2063d4d12c53d3209773d1ee7143d1cf5f03d1bf2473ceaa2313c972de83c7ebbf73c5cd0913c5aaa9a3bfcc4b43bfbc27a3ba372423b5da4af3b58f2743b4b162e3b050e923b0326b43b02a7df3add98ba3aa5591d3a6372fa397ac58c
  | 7, 7 => 0x4a026ac849b991444975db0d496ae10d49693c0a4938d5194904ab374887d50148558ac14853a48d4851f9d24833548e481091ad480d3d1e47a969a6479e8e804794c8ff47465a85473a6d924730886946d957714697f60b46948b90469151e1465ee9884646e00c46427c0b462579f745f648fd45b55205459ded534566e4914561370c4561192345563754452d3667451526ee450d58f644b0b53e44b026eb448280fb447eb13c445383ff43f8662a43cf998643cb05f943c7363a43c11da543b8558143a4a4f943546aa6434d00234347ad1e43394f93432629ee431abbf642fccdc142fcabe042f642c242d10cac42ac881442774b7a426fdff4424c735b
  | 7, 8 => 0x55073dee550243ad54a144df54450db6543b7cb653fd63be53b9b2f65396465d535d66b752ff7b5d52bf5a8352bc8da352996d67529841815281bc6d5271f78f5270ec6c52685bad5247c3ba522087b8521771ed5209225151db4f1a51d54e5151c02e4f51aedafd5155653250fc017750f4e59f50ecd6eb50eaed9850a81ba6507618bc505581b450429db55019bafb4f968dac4f85907a4f5a6fd74f1c75a54f09552f4ee201a54ea1146a4e83672f4e31041e4e0c143f4defa2b84debd2f94d7639994d5926574d2671384cd683a94c8b8f134c73a7f84c36a1474c2e2dab4c05db054bf0c2b24b97d5bd4b9779ef4b3259c04ab175a44a699e564a04c698
  | 7, 9 => 0x5bde18315bbe88115bac091f5b6661675b35fd075b1b4a615b115fa35b0dcb595b06cf325aedf30a5adf0cc55ad7cc6a5acce2325ab8a9c85a6bdfcf5a656b815a4c1c605a1effc55a1b567d59e37c0159d40e5959d36fc359d3587659cd3ac959cb464e59af50b7599470e759544cc1595448ac5917dafc58f7d5b558c2ef5958ba392758ae9f1958acce97588e54645879cfdf58612ef1582e833e580cf400580aba2258039e4a57db40a857d2ba8357106ce856ba74a256b0486456abf8c1569bbfb456713ef956590b95564ff1ed562ac0745625f8ff5618d38c5615530655fd478b55eaa36555e7a0d655d9162255cf56fe558ba28c557159c5556d8a06
  | 7, 10 => 0x656ee7d0650c7800650a986e650a3aca64a6aa8e646a747563ccff87639fcb4f639d7a81639bfb9063965c286374cfd5635d9b2a632d205c631c727462be7bf962b1239c6245d4796236a9ed6205d88361e2833e61dbafb561c7627361bfce04619b70616167af936135198861339b4d60d4322560cde9b360a2f9d260a070026098d66d607e89b7600d094a5ff166b85fef18d95f9f75fc5f8fed345f3975ba5f32ed555ed1d7c75ec5c5885ebc28465eb798db5eafa1875e88f3ec5e51e7415e0c87405e0ae56f5e0044cb5de6174d5d995c535d97f1e35d4b27ea5cea96295c79e38a5c70ee4c5c481ea25c3394dc5c22dec55c195cb85bef74535be7e2d4
  | 7, 11 => 0x6df716036dead8a26d6d66066d1f6fcc6d10cd446cfbca986c8765fc6c7da07b6c745d036c2278c76c2090dc6bee9c076bdc4b156bcc8d236b7905a66b3a5b5e6b391fdf6b3586e96ada239e6ad963c86ab557686ab26c446aa9d6126a9e29816a6c21046a41c1ec6a161b426a13ecfc69c9e54d69ad8c55699d812669904ec9698e569a69658e9969548d24693e0e7b691e016968fa1d6768c3f13e68b9841c688135c0687a19e86873576267f8c41b67d0bec567bd3c87679b211f6798fb2867986503677670876772a0c8676e54196768cb3966c0728d667cc29c667a8d8f667a7b56664177426640f86d65f754f065da3c0165be5a326571ef8f65706683
  | 7, 12 => 0x79b74c7a79700e8a796f8bd67968f2b2790df74a78cc9b0b78c8bc00789d0a567887c6357862d689784a37a4780f8a7d7799289e76f1f9cd76efe9c576dacd3476a6eed2769a5a157683d0c076509899763e9c907634d5d0761777c47613a80575f001ec75c101bc75addb78755c3d4f751d262c74f44fdf74e99e5174a9319b74a69c937464cfc57440dbf174391d8f7434af2073b7125c732582b7730b3a7572d87a3472d4aa75729b2e07723dde11722f62307200f1ea71afb5527168899b71686d2e71541dde7150dfa17124adf07114f9d670fbe21470e8ab9670ac39d17084376f706b86f56fef05cc6fc2e2136fa458616f7b6ca96edf7c9c6edb8396
  | 7, 13 => 0x8315c73283079e2782e90e8982d3f19e82c9e5be82afa0b182032e8a81dbb5a881975c2381957b358162bb0681573a698153a394814109e7811da4dd80fe7ea680c37e9880a29051806943d180458e7c803d6fd28033629c7ff196777fefa5537fda735e7f4a638f7f42d0247f2ae24b7eb814087eada61a7e96f83d7e5eb0787e00b2787ddb18c17db8330f7db5a8e77daf3cfa7d80e75c7d74283c7d6e9ad67d59f8fd7d541a817cf70da37cf447637cde0bb17cdbb1ee7ca340437c2e85b57c1ebfe47bd8a2127b594b057b309ab67b2c7ce27b2225937b103aa87b0511687ac3e1087abe265c7a7d2f647a5ac6337a0eec3279dbcfc679d5350479cb08c2
  | 7, 14 => 0x8b4447808b3d77738b2d69678b277e8b8b1cd1a88af29dd38addc68a8ad5ef488ab9e18c8aa2abe88a7d11458a5eb2458a1656d289fc41b189dcda8889c7447a897ebe3289673af3893198eb891a677e88d9522788c3bb4f8898b6948888a2cb8884d30c887eba77885da751880549f08782d64e87601ee08741bfe0873c288b8723ae9a86f7ae7a86df4f4c869f7617868b04e4865fd91e8650870f863b1f63862acd24861c72c9860bfef685f0e40385c3ded685b6c12f8575735185646c2b8521cc8f84a52c198499b5128453f5e7844d6dd9841b710b84135e9583facee083f73f8a83e19bc583cbd3c083a07057839f310e8381d86c832cb6db83199136
  | 7, 15 => 0x954d6df6954c91e4954a07bc950aedc494f2f8bb94e8795694e377ec94818a6094726a869466b5f39462e6349437159c93a98caf93603403934ff48a9340ec70933d1cb192be588f92b6846892a7363a9259b73a9242a35392118e3991f9a4c091f26bdb91b41eab9194207b9111ab4290dca57990ad385e9095308d90943691908ca32690861ac19063d3a4905e9fa39048e8fc9026892b900e35ef8ff3586c8f9f0b0e8f8b65ae8f58e8148f46575b8f2d48e08ef1cae28ec351418ea3cbff8e772e168e6a85208e6302838e3e1a658e26e5f78e0f90388def742a8de2f4e38dbfb3148dbb6ede8da4fddc8d5c2ede8d41ad3e8cd297818c488a708c3afb68
  | 7, 16 => 0x9cc727419ca61f269ca607d99c926e6c9c8f302f9c82001a9c6d66999c4f282c9c31e4e49c26f80f9bda45ea9b9703f59b6995939b2a611f9b27740c9b1923549b1514779abae1599ab9bd379ab8455a9a96b2f49a4cc1059a43ff869a36f6e09a1dcd2a9a05b94e99c82af199baf76b99b2b20c9991c45c9954210899515bfe993636ee9914f27f98a206619897bb259878144a9836ef2697e9fd5897e44fd397d96b0b97d1cea797bbf10997991d099773f4429733ce05970f84cc96e6ea3396d72ef996d0132196ae3f2d964c72dd9644366c96305e10962b571296193864961568a5960ecfe295fb78ac95e3881495dd26419595c712958003e0957a4427
  | 7, 17 => 0xa60e8feca5eabc38a51e9380a4cc6d29a4b754d6a4addc64a4acb5aba48acf09a45e67e1a4586718a451de7ea4132b1aa4011212a3db5ae4a3a12717a3a09916a39c9fa5a375a935a3731f65a36095aea333f748a32d150fa2eab5a2a2b78801a2b50c6da2b0c866a282f945a256f925a24ca910a22ff8d2a214873fa201a11ba1e53f60a1d7f3e0a1908e8da18ed7a9a12496a4a1146739a0eca533a0e8d574a09a8ddda093d74aa0855b699fcdc33d9fa66f5c9f7f2c7f9f67cab99f6606e09eec0c1b9eb146729e454e899e33d4ec9e249b249e1a9bc19e05ebda9deb9d439dcf7e389db572879daa7bcd9d49131f9d3f16bb9d3e8f329d3b34c19d1ecbc3
  | 7, 18 => 0xaf957413af7e5c2daf78aea8af470c66aefb6134aedd819caedd696eaec74e9eaeacd1bbae8912e2ae7c8ff5ae619d0aae47e3bcae45eeb5ae37ebe9ae0c6870ae0bcf42add89541ad94786aad818e10ad6167e4ad417f18ad21d1fcaca10b94ac875790ac803bb8ac203c81abc60d81ab7bab3aab6a456bab49c28aab460820ab4606c5ab2ec0f8aaf7e2b6aaf36980aaab18bda9c7d79ca99b873ca99385afa9744f92a92f1188a9105c9aa8ca0453a89256c4a86dbc2ca84315e6a82ed5cca82101fba7f0bf8ea7dcea2da78a56b5a76cd643a75d1072a737af33a73369e3a72c9ac5a70aed3fa6b0199ca6a2fb5ea6768364a6434759a63fddc9a63ccbbd
  | 7, 19 => 0xba7e9e8eba5a3a37ba5539c2ba40554eba3af7a0ba2fc850ba021482b9fbabacb9ebe400b9ca7d3ab9a8cac8b9a82248b99ac449b9947db6b985498cb97b98a3b93a9098b92347fcb9214571b9114bf3b8997bc3b86683b3b862b3f4b82ebfcdb814b764b7d88107b77a4e30b7799edeb72f4b60b708935bb6ecff02b6837379b645a547b643ffe1b6358400b61974efb554a760b541d441b53a41a8b50cae64b4d3a14db488f14ab4881007b4659c05b42135afb417a2b5b3f5375cb3cae623b3686ebfb3679173b345a3a5b299699db23ccd8fb2346270b2069b61b1838f47b16b1da2b15ac357b1200722b086c2b3b0772feeb00c731faffbd78dafd5efcc
  | 7, 20 => 0xc62abf24c614d73bc5f87b2fc5cb22fec5bbbdecc57fd30dc54df820c53eb494c53b428bc528d73fc5067b7fc4b27af7c3566e41c3453c22c3291744c320783dc319e2a8c301a16cc29ee904c27d16ffc2721e93c26e9b1ec2240c3dc2024609c1b1df49c18ac36bc180557dc16eae9ec165d7e1c14d8895c149b8d6c12f7080c10c1b3bc0e46e0dc0c3705dc08bbe84c00c24dfbfea19b4bfe4af07bfe01b33bfc6f6c6bfa28893bf851e63bf1361a9bf12365abed1f422bea46b23be952dc2bdef28d6bdd12a92bd9807c8bd5f69aebd310699bd16353ebccd274fbc5ae0bebc1d99c2bbecc5edbbc46b4fbbb4f983bbb129c4bbabd414bae2b179bab6b066
  | 7, 21 => 0xd2c8a743d27d4fe6d25d8c25d1d4b423d1cce4d6d1a93217d1967357d18042d5d17ad107d17926fdd110c9c8d10ff778d0e1c93fd02ede41d02bffeccfed907acfeb0639cf5db29bcf12b045cef74cf6ce8ad382ce87419dce7d04d9ce6b659dcdf5d88fcdebb28ecd93536fcd2b61e9ccffafb3ccdf73f7ccbbc728cc930831cc4907c9cc1d501fcbb2878ecb9f0c58cb87cac1cb349801caef64b2cacf2217cabe2c2bcaa503a0ca5ef8c4ca546425ca537f57ca1e9de6c93f10aac90c165fc900de10c8fd7c87c8e85d97c8e2cba9c8a53b6bc88abdc6c8897092c87d6749c86aea85c7dbd7ccc7c050a8c791c312c778b946c76e4c2ec76c6475c72a8082
  | 7, 22 => 0xdc03037edbe718f6db6ef034db5cce65db4ac3addb35588ddb0d76b0db01d33edae3d806dad66d4bdad3c4a1daa86f83da4f6143da434f04d9e0ee8ed9c76370d9c3afa4d9bfdfe5d9bf4152d99fed98d9941435d984ba31d95e4051d8f3e2e7d8e17f45d8c624d8d8bdf33ad8b63777d8721ea9d8687675d852b343d81dd0d5d75e8d0fd75ba1add755da3cd73f0427d736e768d6e7a459d6e3eae3d6e2b88bd6deaf05d6b9fbc8d698d3ddd696775cd67a5851d632e366d631ba0ed5e6dcbdd5cf4814d5a576d8d59a424bd598dff9d57be9eed5552c44d51f7162d51552b6d4887a32d43a869fd41a74ead3e45aa5d39eec29d36befc9d35043ffd2d73420
  | 7, 23 => 0xe4966ad9e48b600fe46f7636e45981b3e3c33e93e38f2d78e38d9811e3764d97e348ce23e33cf692e32ad7e4e2dcb27ae2914eb6e26d9beee24c29f7e2436074e1f35799e1c1c407e1785573e14f34efe0f74a87e0d36f7fe0a55549e09ea1a6e09835b3e0750ed4e0528bf0e04d6edde040fe95e020042de00de57fe00de424dfe7fdf1dfbfc015df99d6a4df72f61cdf6ad04adf67008bdf21d78fdf138139df0936b1df040b5bde92f440de83f433de78943dde5b630ede4dbcd2de3f5106de3c0575ddebd2b7ddde2f58dd74b5c3dd4c907edd35998bdd10cae8dd06e3d7dd06d371dcb2a304dc8da6cedc79da45dc51bba1dc46d9ccdc240b61dc0b8b92
  | 7, 24 => 0xee91d2c2ee848777ee838cb0ee803053ee12c54dee04b134edfe44b3edf34286edecae5aedcdf96ced7dc820ed7b3b92ed2d3eceed06602fecd22522ecc68363ec9a86ffec6e369fec62bad8ebe30bfdebaed3bfeba52384eb650627eb093577eae1524eeac36ef1ea51b237e9f1eafae9f1943be9eb6b25e9e2bbb1e9d791d3e9d3b847e9cae13be972b5cde93d90ece915f6bce90f7b50e90f7b20e8e13f4fe8b2556ce89dba3ce881f5cbe7bd6f55e7baf5ffe7a85274e77177a8e7311744e6ed781be6e489dbe6d3c175e6ce78c0e665c088e64eaf5de6334511e5f2c308e5d30d51e58377c9e57096d1e56e18dee542f83be541dd61e50cd6afe502a835
  | 7, 25 => 0xf782419cf75ba0adf744f45ef6fb34a4f6f4ac3ff6f0d81cf6b5bc52f65218f3f629f526f62716d1f60d72a5f5e7bc4bf5b7100ff4d2a7daf4ca2b9bf497a006f48e01d5f43f2e9ef426ae25f42694a1f4211c37f3ee0630f3d61ba2f39fce9cf399338af3733036f35d4518f332393ef3087430f2963213f23c1858f21b1b9ef217ee22f1efdc8af1eae380f1ce1097f1bbb429f1ae6274f16b38adf153a027f136cbbdf1260796f100029ef0d999e6f0d31038f0c49457f0b9eb6ff0a4ef4bf09b91cef08f38a7f0799319f071128bf04f03a7f04df3e5f0296f4defe25941efa703a7ef7db586ef34e2c8ef2c4c96ef20880feef07f60eec43870eeb6f947
  | 7, 26 => 0xffd17f63ffc4e429ffc1146affb3113aff8787ecff86098aff3d1588ff13e819fef6abf1fedd3cb7fed6b074febfb154feab6644fea35548fe971ab2fe69be24fe5e464afdccdb51fdaefc54fd895fc9fd676c26fd2ce99afcd7b509fcaec632fc3eb1b8fc1b9f22fbf76859fbd8e446fb88fb78fb5e8f05fb2be108fb1d8b49fb10699bfb05e5a0faf320d2fadc7545facfb439fac76b08fac39fa2fa61e6c3fa5f5a14fa5100d3fa25ad8bfa237a67f9db42bef9c92410f9c5922bf9bf23b3f9b38880f9ac0c94f98a212ef9333263f914bcf6f8f99c2bf8b725a4f896582af8864311f874971ff82e5cddf81dc485
  | 8, 0 => 0x21d460ea21a9023c216845b42085ba6f204508b51fd5f0941f505e561f28e87e1ede1f2a1eb180c41dd482a11d43fbd41d0c61251c91f0b51c8d2d2f1c3bd1d81c1160c61c02e4e51ae554351a51558f1a2ecfee19c2d80519b15e68196926bf194eea6e194d07b418ed5c0818bc18ae18b98c20186b8f5c1844b0bd1773f915159b56a615303b88147be17a141f8fdd13b478a2128177ed122bc8a911c9fc5911b6e00f118cffeb10eee49c10af5719109989db108a8de8106602d20ecd7e060d31a8270cda57470c5bdf350bedd9ed0b8bbf6b0af1fed60907828d08cb2a3507a3890607852a5a0544cdf6027537f6021cff9301b8a8df01737d880132a60a
  | 8, 1 => 0x42ed440f42a809fe41e4c45341a234a6419260b7417604ab409f8ab4409e34a4403004733ff1a89f3fd242ec3f521ef63eca17bc3eb72f933d9f9c853d0bb5b13d084ce73c8ae61d3c79d3023c05e1c63bcc4b8e3a4a87f93a1aa6c23889bf72387f886f376a4f6936fa74a836aa157735db239335a8333934f9221f34bd92e333dbc03533ac494933833edf32db8bcc326a887e31c32ec331c1895d31b30d7c30bf5dbd3069bd2d2ee5f83b2ea7d59d2dbb214e2c9d909e2c8995d12b5379482b384c952a9cb8fe2a339e292990644b292c0d972900b4f728a5bcb427a4a97826c74c062563fe1924f1d90e2492319723937e852238b79e2232fccd21f40ce0
  | 8, 2 => 0x6716b4736640f86d64ede01564bb1a6863ff7f4763e020e4630363cc61b0ce8d619f6a45615096cd6131850560c081b760965ffb608a602b604bbc7e60364b426013f4555fecffb25e0ed8325d319ff65c6c86d75bf8a09c5b1760205a910ab55a448281595bb8d458845ced57c46348567057c4563a3637555e780a5514da2a55119db153fc1e265325690852652dd551a2f1b55164663950ba5f8b509cfade4f1c75a54f01e97c4def43ed4d26bb934c8d80f44c42c72c4b8b4c2a4b0d46544a258bc548be36e9479295b94749554c46d9577145d1eda1452bb7f644aae862443331984422c4e7440fed9243cb0728438a0115436b49e5435961484307780a
  | 8, 3 => 0x8436264384013fe783b8206d83490ab08319913682fc9636824ebd76816c4ed881691102814773118128f3f38112770580067e947f2d59fd7e2a903d7dd7bdf57dd6920f7db0481d7d57e2b57d55c27b7c3a52057af98ef17a98c0657a5ac6337a076bf2794a64cd7937382478e4f5a278d7caf17799289e7774f1d576e1ad9c7670aa4e7663a7c6764d3db575b7bbb075a33707759045d8749a204b747725a77414985b7278be2071cfa26f71801e447134998b7082196870227bd6700149d46f36b6b86e85fdac6d686cfc6d42739e6ce0bd3b6cb455396c3774eb6bf5ec266afb3f026aeac5db6a866f276a20792e69904ec968f8c50e67a3692b6722ad00
  | 8, 4 => 0xa05927dd9ee8568d9df24a1a9dd97e959dc6e8679d717a869cf9c3bc9cee05e09ca6bdbc9c82001a9c26fc249bea8a5f9bca85189b4c7f429b0132a19a8d182a99661cd898fd6fd798a7fe439790a9e095f9626495dc7a0f95b97c50956af0e495546bd094ea215094dbd1b49492ddb2948431fc9406f9df93bf864e93080b4c92e1305c928a05769150519690dec3a29048e8fc903af60b8f0950aa8ed4acb68ea1b5b78d8425078ca877188c27a7848c0b847c8a713de389941c6688c8f86088c3fb8588a3b6dc888801688828e6b7881c49d687abe572872633628646d6de861a5c8185cf5b4385a3bc0f85823cea857f377784fccbd184eda14584d2c175
  | 8, 5 => 0xc1522335c11b76cfc0edcc81c08ae272c088584ac026c9e4bfeb7902bfb0bb14bf75efa6bdf4d4f6bdb79b24bd4fdec7bbc46b4fbb9f4a6ebb553d6fba322c81b96ac126b9653685b89a7f6cb806c79fb800f691b7794bf6b6b375dab682980eb65b2236b5f8321ab5f481dbb5e0fc76b51da5ecb3439a7eb19e29acb15ac357b0f511bdb0bd8805afe37ca7af359018af0a244eae6ff2a8ae08364cad70d8e4ac6105fdaba98afbaba7945fab2b8525aa6baa8ba99d0106a92e1f67a906a98fa8fdcabba8dc75baa8aceb64a7e190d1a64e8b36a5ef21d7a549f6c7a52b97c7a5095950a4c92733a4ae5f18a451de4ea3d3d878a184c90da0bdc985a08ce91f
  | 8, 6 => 0xe337d007e27df1c3e2182b15e183f5d5e157c57de08821eae042b81ddf1b03fddf0b1436ddf5fcc6ddce86eedd44ebefdbe0235adabcacbbdab6ff36da39b1c2da067d68da025fd3d963f390d916e5cfd7c5a81ed753c3f4d69e5019d68458aed676da41d6363344d5e9694bd5be2d13d5053b33d4d1d63dd4034cd6d3ac0cbad35f5289d358ca24d271ba71d14ce07acf54f589cedaf033ce16f6e3cdef810bcdc54d36cd52d7cdcad7f953ca965058ca1e5d15c972257ac92fe007c9123a57c90dcec6c8f3c315c7fd48dcc7abb727c77d5d96c6dc9e7ac6579413c5825014c5742e9cc5547d17c52d073fc3d12e09c3753fb4c3101f35c2157f87c18ac36b
  | 8, 7 => 0xff652815feaa4057fe09dc14fdf7bd66fd1304b1fcd4c3e5fcbe9363fc4e4806fc453af5fc2019cdfb6d2ecffb1f7172fa359d84f9d0f0ddf8ec2452f8d1a3fdf6a010b9f5b49804f4ed8e48f4c886ecf4643038f42e45c1f3c7c4c5f3c7c120f06727cdf029aa86eecba126ee18b783edbb678dedacebaced03ec8bece124ddec85e6b5ec663512ec01c0ebeb7d2b56eb406b8feac36ef1ea5d0618ea36d74ae90f7b20e72b167be6a45857e62388c3e5563db7e3a3bb46
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034d8af2972c7c050a8c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce73ba45360242a74e01957081117a485a0167ebc1d0bc67278
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1020a8246020010500048c08004c804031810010005901302002128a102601c940514205004040d22840a00f6500059014016ca280b102802d546081049006328c10201200c708145002401002280b102603d840416401001aa8c10201200b741a450814018a8348a102803d84041640100a384082c80200f6101059004010aa30408248039c204d5009007b28002c80a006001a45081401ec12a20804805d835481009007aa0d10209200e7041254024020000000000009d940016405008000000000001c651820500401
  | 1 => 0x16424800000022a011028009542500300000008000440a0010416400c08008c82c409800011825402302002320b1026020020402048c00004ca000118000119058413020023040a0060000204d5048c04000a902091800008142500300000000102440a00000164008140000004051000001a45081300001328a0046040026414048c000000004091000005940012302000328a0046000040016104c08008c10201180000950181230200202800146000016002048c08004082c801808011920500301
  | 2 => 0x1b2010246020036416204c00000d2284098080002058813010012a2a0046040045514104c080040a00091800010145081300001aa408246020010501400c08006c82c209810001a450413020013201024604000009504881400c0a120118080081008123010000080a0040a0006895400c040082a28209810010005901300000824a8246040062514204c00008c80405180000d525002301002306a8046020000816204c00004c00409180001154508130100200050246000020514008c04008c12a80180001940080a300
  | 3 => 0x230408046020045016104c08006a80409180801181040230200102a0212602004040a048c0000808aa80181000000000000500000408244000000014048814000012a011028000005881201001320b0826040065002018c08006ca28011810000000000001003088a8046040036414048c0400c4a028018000118205003010002a208246040020495048c04000d0aa801810011805881301000008002440a0036416204c04004ca000918000100058813000002a408246020040416400c0000001aa011028010945081301
  | 4 => 0x10280a006020026540424c00004092a80180000d502812301002280b10260000600d5048c04008c9020118000099059053020010280a006000026415048c00000a80409180800d945002300001b28a0046020010495008c080000128011000001a2550030000232010246000065041048c08004a9028018000000000121050012a010246040010540414c08006c82c8498080015050123010022a8a102600000014004880000409aa01180801942041230100232408246000020415048c00000002a091028009905012302
  | 5 => 0x102a02126000000806048c08002ca000118100000001001050012a208046040061095008c08000d028091800009940002301001aa4080460200624d5048c04002c8280918100181354123010002a050246000040016204c04000c8a80118100181450813000002a050246020020416400c00000002c8010000000028122000030284a006020020500048c04004c828091808009905900302000324a0046020000081008800008092a8018000194204123000002a01024600000001620480000c012a091810018845402301
  | 6 => 0x232408246020060455400c0800c422a011800004105412302001b20b2026020026540424c040000228011008001a204123010020240a006020040002048c0000c092a80180801010588130000004050246020020501048c0000c0a1201180001012050030000202010146000035415048c04000002809100001154500230200300848246000000000000008008aa280118080195204123000032a800246000046481400c00008c10209180000d9059003010032a408246020040002028c0000c4a02409800018145081301
  | 7 => 0x130010246020015501400c0800809280118000185450413020023020a006040026415048c0400c4a28409808010140006302000008a00440000620d5008c04008480409180001014000a301001028a0046000005414048c00004a9020918080118204123010003440824600000080a048c00004a8820918100101008123000022a8a0046000042416204c000020a280118100019250023000002a0a02460400000000084140080a2840980800990590130200212408246000045416204c04002ca80829810001a10412302
  | 8 => 0x4082440200001090088040000212409000000040412201000000100c4040000016404800004ca0009180800954050030000312809026020040016404c04008092a80180801940080a30100282a02126020040014048c08008a82c40980001954001230100128808046000020509008c00000102c20981000d90080a30100232408046020020495400c04002080409181000952050030100102808046000040416400c080080a12801800018125500300002020b2006020062501400c040000290011000011905012300
  | 9 => 0x20220a0000095400804000022a011000000000812201000006a824402000014940480400000aa80101000000541220000000828044040000101048808000012a0110000000400062020000080a004000000114204804000001409100800001050020200000808044000000095400800000012a0910100000058412020000040a0040200000d5008804000000409101000000080a201000002a00440400000940088040000202801008000020500200000002082440400001150088080000228209010000045081200
  | 10 => 0xb2124020000041008808000002c80100800004500220200000030244040000100048808000008280901000000000210000000a0a1240000001000488040000202051000000020402201000002a82440400001000288000000212409008000042402200000000a8244040000115204800000022a209010000041441202000004a804404000001641480800002020310100000054122010000080a004040000095048800000022a4090080000404122000000084a0240000001090488000000028091010000040412205
  | 11 => 0x20020400001010288040000202409008000050509201000004a80440200001000088080000200011008000052501200000008080440a0000101204800000028084900000002050120000000848244020000014048804000002c80900800004000220000000a020a40400001010088040000280849008000041412202000000b20240400001010088080000000090800000040012200000002a80440400001000288040000228011028000025412201000000b2004040000081404804000022a011008000042500200
  | 12 => 0x80880800000010510200000001022020000000008404000000009081000000000a101000000010220000000004244000000000050800000000002102000000021220200000000184080000000808810000000100101000000020220000000004004000000000208810000000012101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x901c2212070242209030401e0e06824180703824160a020041208038180a04018080200
  | 5, 1 => 0x6812040506404180b8102c120a8502013
  | 6, 0 => 0x1b0d46833190c46001178b8022d160ac54291409c4c251208c44211007c3c1d00804381b
  | 6, 1 => 0x26004964a2312490471c9188a44218a466421b10402401f8b87c3d1e0ec7439178e05e37
  | 6, 2 => 0x33998ca4f3218cc4613017cbc5d2e16c705a2c9606e572b154a85329144a04f27088684d
  | 6, 3 => 0x1907cee761f9d8ea74399c8cc71381bca62a2a894dc6d361ac266a1d9a446541c9785a68
  | 6, 4 => 0x8783a1b1ca148a3b338d872840e20d048100a007629189fcfc7d3e1ecf479221d4a678
  | 6, 5 => 0x4ba58a8394aa50bc3a0d979267649245208f47235182b45804d88a142244c78441190e86
  | 6, 6 => 0x14968589f4f1e06260140b0682d2ea75382b25a6c529a1f805221e2925d0a990d8f49e98
  | 6, 7 => 0x9d468a531804ba4031124d2752a29146242418544453c28540311d8d0702f3e96c702f
  | 6, 8 => 0x5519d3497532a4ca3b0d99150803ba9cfc641f96402761a9d0b60126164de4f39a989653
  | 6, 9 => 0x290d8620114ad4fc2c4914968b3471d80253570b164b1458bd147338ac15eae4e2b558ab
  | 6, 10 => 0x2c0dd16555e2ec985048ae9723215a1c02a5220050e401ca6042801bae002395bad89477
  | 6, 11 => 0x5880544942a091825e14928ca640db0142bf172f8e0945e110bc3d4ba40b275170f468bd
  | 6, 12 => 0x6384d1cc65f8ed8a642218402661c16d862c309bce8553aab8b2444db1186c24d8ece82a
  | 6, 13 => 0x471f8f62200a5d62a6651645c8751290fe7f26324ea3900b217e394da905252099d508a5
  | 6, 14 => 0x6a26d18d326805a43968a51a05e67890bc4f672459a753e21598cb5a9752092421940264
  | 6, 15 => 0x44374baa45db71b6a417afd7c5d2936836016c93178d8008b1ae3452af5acd5562ec581f
  | 6, 16 => 0x732f1d2e85139caee672b9002e3390bdc43b70b345ee01fae85c9031a890edf210950ede
  | 6, 17 => 0x1e8e49ecd6c9f198662a004585253a091c013fbb9da741515536ec3e2a83a7674251d6ea
  | 6, 18 => 0x2a95cea633badc7a757a15c023b798880273373c88ef1780e46add008e4ba213aa79de8e
  | 6, 19 => 0x7db84c2865d2f1c0fa15379f25e7c289b8e8189e100be4a3dcbc7d361b1eef67a87c6e44
  | 6, 20 => 0x75b804aa41c8d4fe5d5f0fd0c3b5200402e94639df8c5411d4f8e43a004022c29a2cec5a
  | 6, 21 => 0x39c05384a3b26a001d51978e233129fd4a957f9f57e7814a88f8857f21046e07ebc9da25
  | 6, 22 => 0xfaa48ea47c0053cef00c150052808911a0177c11424f3c20a090377408ca78410ace822
  | 6, 23 => 0x5a8ddf8012d8e0a0f68422c02f36c3ec02ba792bd7d0712bb5d6f779b54f0876f8960c6c
  | 6, 24 => 0x33005050d290f61857772d2167159c2868531dc25749017a71589a211716c453b948023f
  | 6, 25 => 0x3c239506179999162261bed78f239c3caa2a1299c3a3b4f3bcce80624387e76009d6087c
  | 6, 26 => 0x3f92a082b730894506254048f11199185e01148fc66241c9c50636508f44601883fc02b7
  | 6, 27 => 0x84aea24017b8945a242514990394fa85f25f1c1796a6000a9466617313cd8785b87044c3
  | 6, 28 => 0x22c54a8253a93cff146711476011f804462d7b9fe1a5b31958a62e5619469131e9344a5d
  | 6, 29 => 0x7e24ca519592f0f2e680be5507200c255470862b2304a8b9c4e68717458881d171ad2e33
  | 6, 30 => 0x188671a
  | 7, 0 => 0x964ae46749548d784f5e4a59b285100641279049a4b2491c8a42528fc823f1e8ec70e91b
  | 7, 1 => 0x654e8e939961de63389b9de6125934d9cd319a4d45abc564d14c2d99cca3f31984be5d2d
  | 7, 2 => 0xd0944e6a0b287f409828918013c1e273303ba89782966cf27f3e8e0a67aa69e1dd193b
  | 7, 3 => 0xa5c6e4e4f148b6532d96cca948c561c00321a4d228f2700ce67346a2d1243439c8a65325
  | 7, 4 => 0xa5d505c2da9d4a7e0165546a14f290069cca9e4ce9a528da9a4d2990c8e9531a313e414c
  | 7, 5 => 0x66d626a0100ca4f12916d3640749448c0278974a68401abcf25347ab4f2a155905123739
  | 7, 6 => 0xae0feb42990ccd235bad0a664299c4cd234b5e50a9721909c26559904c28f279e1d6a92c
  | 7, 7 => 0x90d8673231fce2422db039abf4e9252dcc8ca5806655e9839a42bc3c490535daa4aa5924
  | 7, 8 => 0x27ce6474c9dd99ccac94caecaac99d7053318d8fea937b24c26d6390cba57629a4864ee6
  | 7, 9 => 0xa3c9d788c009494c018ececeb2c924a403209a56e3d3348cca4d5b9da463a3e9bc964d55
  | 7, 10 => 0xb50a68353b254642a61699e8f273a56d7877b49e2bccda23294529905a0f13348d9e413b
  | 7, 11 => 0xb14864b268dd3e496651560032d3bd3cf164a3c9e9b3f9ed52655b53232916b169ddb32e
  | 7, 12 => 0x565b6594e96486974793c94e1208fab24b2d90006bd48b64ba77329248e542f91a8ab6ad
  | 7, 13 => 0x5e006a932ad4b923253c4994d20954aab270460a4e96ea720403219c482492e94ccaa74f
  | 7, 14 => 0xa94823b2ab7d585b2199a44f129924cd2352994e69133534b1cd4b1f55277625350aab3f
  | 7, 15 => 0xa5c926475b957a6571ac568ecada4005ccbca5c82a0bcadd1241709028a652053579195b
  | 7, 16 => 0x97288f12eb5d9c52e6b5af28c01ad55266913bc92552e65486bd5b994ee42ca16c7ec773
  | 7, 17 => 0x8dce144bc29539588c98cb4f17294d7a3b297bc9eac70aa4ad795b91d387f6ea2dd2c74d
  | 7, 18 => 0x48cb27e70530fe3e01b55345f3b16dda5755901e1cd21aa4b4f14b96ca2b93391dd68f27
  | 7, 19 => 0x9dcb4033b00a32a4748faf2bb453ac7e476ea74fe3e3d98486413ea0a99cc77a2cc14d28
  | 7, 20 => 0x6cc82353b9ed2ea7681ddca5b1f734f852a296af19474b41d25950ac1e288a296c819577
  | 7, 21 => 0x951e05320964e24333462465158985154d69734f0eebc5e566473d3a39a76e6b4a9a8aa2
  | 7, 22 => 0x9248652e6bc52e667497d3aa94856d24035e9851e4e70aad29cd39b7ca8f0748fce6ea74
  | 7, 23 => 0x9729a5b523c5bd794b961e2408c951e07f2b905d248789cce1955e90b36a14790d3af2ca
  | 7, 24 => 0xa64b5ee8c96c8246bc99a467877564ca7920bd3665401385ac537aa24a85b3c5e52e5201
  | 7, 25 => 0x5e5aa554d992987c3d3a570ef24ac4aedb75b3af264a25e4ba8f27a3c92672a514fed075
  | 7, 26 => 0x984ba56771fab4a53c9f9de8d748fd36bcd9b08fc9f41974745b2d7349260789f4b68e29
  | 7, 27 => 0x98d86432b97d452321734dab142a5d12733096c8dcd1b91a8a411fb3006e83f46484031b
  | 7, 28 => 0x9cda257239946dcd239039a593e92a9ad33f3c0eec48c00ce637388ddd54ce600cb2468c
  | 7, 29 => 0xaf0047f75af4ae96a294c6e733e914f8f02996482412c7bb2a673348d4ab0a690cc25734
  | 7, 30 => 0x3bb9aa72eb4cb2b68c3bc8ef32192b368c8c922f23477734f8f14b924ee73549251e6537
  | 7, 31 => 0xbdde4532dba0a65b4e9e4cd2278a448159259354ea14693ccaf47892db25d20974a8a541
  | 7, 32 => 0xb7af246cd00ca64724654a6973e1fa99b2e697d39182f925ec032593481791f734926478
  | 7, 33 => 0x3bb2a40d99556237215e516da3eaa8fd7945b19e2974f9994a3d6094d3eb920ab5d68f21
  | 7, 34 => 0xb3806591f5156a4b26951dd5924513de63309048cef29994b9792994a9a8b33b3c8e563f
  | 7, 35 => 0xaf47c03329dcaa7b2e90c8c7f1aa68f6b8a6941c1451f564d65d3d00c867368b24ca3601
  | 7, 36 => 0xaa4e2a922af481cca6addd2407490550e08c14a32415e3858658299da3158bcadcc8e877
  | 7, 37 => 0xca6e12caa006636900d2e8d4b66d868f64905c249339f246863f97d3a512d9114a6354
  | 7, 38 => 0x949dd595491512433b9900673219dbdef47598cb6f764adceebd5b981e2e75373004ed5b
  | 7, 39 => 0x924cabb599739a3b3bba13e8353b4df2c8771fa8a96bc564cd236c96cba91327b8055801
  | 7, 40 => 0x5e56e5f7b984ba613bbb4905e019f9c2cf205e0a64e759c53e48a2a7ca4f14793d70f121
  | 7, 41 => 0x4650a793d90a317878945c2b8779c52e7326a74e69ea6530b65678a3d6e437b93d1e4e01
  | 7, 42 => 0x970065533ae524034b942f2993173518031aae482553da11e14d675e56c7ea29dceefaac
  | 7, 43 => 0xaf492576a8dc7ea12f96de0ee29af55242011fdd696e6954d65b359edc94d2d463de4348
  | 7, 44 => 0x944ecf172b82327722af4891801af481948c905fa5d1f6caf119323a56e592017d7a76e6
  | 7, 45 => 0x514ae772100c86a724384c0032d384b6b74ba3c9e614bb64e2553590398a51f5e4926520
  | 7, 46 => 0x1fcacef30a3c9e433c3acfa7a709049282bcb4d16e732a3cae908cb64ec7f521f8a64335
  | 7, 47 => 0x9e4915801958b67d48980067d3e91bdeae2d9b8065d33990065abc97ce67d1b96806572b
  | 7, 48 => 0x99d464d3c990fed35e511d6b7253c4babebc735fa9b309cb9a3f4a3bc8658e6561c26d32
  | 7, 49 => 0x99a9a974aadcba7d49ba482bc2f9e298e801903992320734a6413295a3003793c4e6cf1b
  | 7, 50 => 0x90cb63f549a806a17a9e1d2354c530b4ee76464ba5153465f85b2d94472714100d799ae6
  | 7, 51 => 0x732f24942734aa3768aa48696a23bdc4e95e99d72554b9eaf25954510b6671b3bdc0ea67
  | 7, 52 => 0x944c80368995395926461e2432ea2d2e534ba5ca87f4b8dc8002775e48e5aa29951a62f7
  | 7, 53 => 0x464cd234196d9ab7321f0be591d00d50f15596c7dcd2114cca9d273c0a6472c
  | 8, 0 => 0x656130181c4620f0e6c51e30b813c616b189656230e78c36167f84c1da6b182c0e07017f
  | 8, 1 => 0xc6af31f8ac16070381c7e247f90c7b2b1d8dc5e27188cc0e2f1188b4e22d2ca461c31601
  | 8, 2 => 0xc86431b58c4e2317891fe2b1985c561f0b86b4805cd7fbfe16d358c66370c78bfe34f186
  | 8, 3 => 0xc56270f7f1fe3b0187c5e371d8fc6e071790c361f1f69c6e370369c3e232390b4e3b1780
  | 8, 4 => 0xc85627e78c89e310787360c7f8fac5a6d369c7e031b7fc6e331b80c0629cd834662b0d8f
  | 8, 5 => 0xc81e3038ec3560f070c5e2eb189ac616d33fc7627038dc1647178ec41c32158c132b0d69
  | 8, 6 => 0xc4d60f190c46430981c762b048cc5e23078ec6e2f1f80c2e3b178ec8e0703886539b0588
  | 8, 7 => 0xc5e331785466071369c7dff198bc1e231b8dc0e37078fc89e2d278c1e3f15585e5630358
  | 8, 8 => 0xc3e0ed38eb4e47118cb4e030b91c42f32158c1607118ac8e3cf185ac1c0e17fac63b1678
  | 8, 9 => 0xc6dff1b80c5e030180bfd62d37fac5630188c063b058dc16070f88c563b098d5e62b0783
  | 8, 10 => 0xc58fcf1861fb9b0788c1608f182c461b1188c5e130181c4d62ff84b4e130b69b4e030987
  | 8, 11 => 0xc81e32070b4da40380c462b057f3c56320783c1e31f8ac1e430b81c0e371f86ac62f0c78
  | 8, 12 => 0xb4b9ad381bfe331188c261ab13fc5e371d85c6e2f1b86ac6071d87c46170b7fc6e37068c
  | 8, 13 => 0x5e6471f8dc7d630278c85feff8146637058fac62f203fc1e2f1b8fc6e3f0387c5e2f1d8f
  | 8, 14 => 0xc762f0180b4e23118ac00ff0591c463b1789c5b9b17581fd631c8cc463ed38dc0e3f2383
  | 8, 15 => 0x3158100e11943fc1da7058138610f184
  | 9, 0 => 0x650fc7e3f38328e070653287e3f380fd9478380fc7eca6532994ca651e07e70380fce03f
  | 9, 1 => 0x78653287eca
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 311 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 311 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 335 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 335 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 92 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 92 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 10 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18109494518565909299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129447__k11_aux

theorem PEqualNP.Outside.V_meta_129447__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18109494518565909299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18109494518565909299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129447__k11_aux.upper, PEqualNP.Outside.V_meta_129447__k11_aux.lower⟩
