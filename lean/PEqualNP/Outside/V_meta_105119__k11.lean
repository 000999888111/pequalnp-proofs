import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105119__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ff00000000000000ffffff00ffffff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xececececa0a0a0a0c0c0c0c000000000ececececa0a0a0a0c0c0c0c000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0ffffa0a0f0f0000000000000ffffa0a0ffffa0a0f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00ff00000000000000ffffffccffffff00ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00ffffff00fff0000000000000ffffff00ffffff00fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffecffecffa0ffa0c0c0c0c000000000ffecffecffa0ffa0c0c0c0c000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffececffffa0a0f0f0c0c000000000ffffececffffa0a0f0f0c0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0ffffffa0fff0000000000000ffffffa0ffffffa0fff0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffffff00fff0c0c000000000ffffffccffffff00fff0c0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffecffffffa0fff0c0c000000000ffffffecffffffa0fff0c0c000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (16, 80), (24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 80), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 16, 24, 24, 40, 40, 48, 48, 64, 64, 96, 96]
def r2sG : List Nat := [72, 80, 56, 88, 56, 104, 56, 112, 72, 80, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [105725723955272, 105656870258768]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf00ce03df00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf4ade57dfab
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (37, 39), (37, 101), (65, 69), (66, 98), (67, 71), (67, 99), (68, 69), (70, 71), (70, 102), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102)]
def r1sG : List Nat := [5, 6, 7, 7, 34, 34, 35, 35, 36, 37, 37, 65, 66, 67, 67, 68, 70, 70, 96, 97, 97, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 38, 98, 39, 99, 38, 39, 101, 69, 98, 71, 99, 69, 71, 102, 98, 99, 101, 101, 102]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38514102256934, 73817724888674, 40833887913254]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaec3d489
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000cc000000cc000000cc000000ccf0000000f0000000f0000000f0cc00000000000000cc00000000aa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3e03f80370fec70e1e0003c0c3766fff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfb4f73fee75ebf394fd9cf766fffca9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_117
def pairsG : List (Nat × Nat) := [(5, 69), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (36, 52), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (64, 80), (65, 69), (65, 81), (68, 69), (68, 84), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116)]
def r1sG : List Nat := [5, 16, 17, 20, 20, 21, 21, 36, 37, 37, 48, 48, 49, 49, 64, 65, 65, 68, 68, 96, 97, 97, 100, 100]
def r2sG : List Nat := [69, 80, 81, 52, 84, 53, 85, 52, 53, 101, 52, 112, 53, 113, 80, 69, 81, 69, 84, 112, 101, 113, 101, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [106743447499856, 54036615483444, 106743647719493]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf83f80003c7ec603f931b365ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8ad7dfed697f973b365ffea57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (16, 80), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 72), (64, 80), (66, 74), (66, 82), (66, 98), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 16, 18, 24, 24, 26, 26, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 64, 66, 66, 66, 96, 96, 96]
def r2sG : List Nat := [72, 74, 80, 82, 56, 88, 58, 90, 98, 56, 104, 58, 106, 56, 112, 58, 114, 72, 80, 74, 82, 98, 98, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [72748998611016, 72680147662928, 72748595955810, 105657038164552, 55157082572856]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x63b35540
  | 5, 0 => 0x95745bd494313c4064925a5d24ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a080a080a080a080a080a080a0941414140000000014141414000000020202020202020202020202020202020050005000500050005000500050005a0a0808000000000a0a08080000000141400001414000014140000141400028002800280028002800280028002805050505050505050000000000000000
  | 0, 1 => 0x282828280000000028282828000000000000000505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x215905862155627105625405
  | 6, 0, 0 => 0x621505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ccffdf07fc00733395ffe10c00fc8000783f0003de7fe0000
  | 0, 1 => 0x7c01fe01ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ddffdf87fd40f3339575410cb0fda8457abf1157de7ff55af
  | 0, 1 => 0x3c015e00aa50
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdd9de2fc2a576ec53eefe4331759021
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 48, 52)] (by decide +kernel) (by decide +kernel) low_120

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 64, 72)] (by decide +kernel) (by decide +kernel) low_103

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (36, 52), (37, 39), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (64, 80), (65, 69), (65, 81), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 69), (68, 84), (70, 71), (70, 86), (70, 102), (96, 98), (96, 112), (97, 99), (97, 101), (97, 113), (100, 101), (100, 102), (100, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 34, 34, 35, 35, 36, 36, 37, 37, 37, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 38, 98, 39, 99, 38, 52, 39, 53, 101, 52, 112, 53, 113, 54, 114, 55, 115, 80, 69, 81, 82, 98, 71, 83, 99, 69, 84, 71, 86, 102, 98, 112, 99, 101, 113, 101, 102, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [73886710780002, 106743447499856, 40902607389990, 77060927472976]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5eda32f29e1bfe3c0d3ddc970467828751c990bba
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aaa000a000a000a000a000a000a000a0ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000aa00aa00aa00aa0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff5500550055005500550055005500550000000000000000ff00ff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5427b164327a165432916854327654326165432106
  | 7, 0, 0 => 0x5432716
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0736673332b40000001c0cc0dff0007fffc000000001fe00fff0e0f80007c3fc3c039f1e00ff0cefffff800000000701cc00000000
  | 0, 1 => 0x1f07fff83c03c003ffe0000ffffe3f8c998cccd4800001ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c2f36673332b4a0a4489c4cc0dff8487fffd541a4949bfea0fff0e8f912afd7fc3d179f1e05ff0cefffffd542aabe4f0bcd110888a9
  | 0, 1 => 0x1706ed502803c001ede0000aaf9c3d0c998cccd4800000aaf55506
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d164980b295fd6c4a35b711ee34c026c324728b334
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 77), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (68, 69), (68, 76), (68, 84), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 65, 68, 68, 68, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [69, 72, 73, 76, 77, 80, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 52, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 52, 56, 112, 53, 57, 113, 72, 80, 69, 73, 81, 69, 76, 84, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [54070977327156, 106760827850824, 54071024437304, 106778007457861, 106777940346960, 110072247701832, 110163248107572]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x43c5ce87
  | 6, 0 => 0xd61221bdce189fc0ab927ca798823a3f33d087b3159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033332222333322223333222233332222cccc0000cccc0000cccc0000cccc00033330000333300003333000000000000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc0000000000000003333333333333333cccccccccccccccccccccccc000000033330000000000003333000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7321c065321b06a753216953210658321067653206
  | 7, 0, 0 => 0x7532106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffff800001c1cff337fff50000fc007ffe00000fc0000000000003fc7f81ee0e003c3f87991c1ce33366655ffff000000000
  | 0, 1 => 0xffff03ff8001f00ff00007ffff0000fffffffffffffffff800000000fc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffaaa80bebeff77ffff59292fd55fffe09292fd55fffe049494bfc7f81ee4e427c3f87993c3ce33366655ffff92aa5557f
  | 0, 1 => 0x6d6d02aa0001f00ff00005557f00006d55aaa80fffffffffffff9200fd55aaa80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8da78dc2
  | 6, 0 => 0xc3e03a50aa938d878b63455073bf584e5c549113328aca9e20e0c8c41cc4b5b9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xa4a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 38), (34, 98), (36, 38), (36, 52), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 72), (64, 80), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 8, 10, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 48, 50, 50, 50, 64, 64, 66, 66, 66, 68, 68, 70, 70, 70, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [38, 72, 74, 76, 46, 78, 80, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 38, 98, 38, 52, 56, 104, 46, 58, 106, 46, 60, 108, 52, 56, 112, 54, 58, 114, 72, 80, 74, 82, 98, 76, 84, 78, 86, 102, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55157149681720, 55165268272692, 77146708396130, 110072264544840, 110072163485776, 77095374043216, 77266833253960, 48508537557044, 55105607321656, 77147045122120, 72680279134280]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 13
  | 6 => 65
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb798c88e23291d75
  | 5, 0 => 0xf70538f0ad0ed57398d5ec977ddf7bb366225b195df69ed3458c773e394c9bbf2db4ed1c29d6492c15b9ba6f0ff80bd604136b7c
  | 6, 0 => 0xf14685fae90c0443e7bafe93dbd65e39d5a02b4fd53f521ecec82badcba6fcd3c8311f92c7524398becd9765bd01454bbc4c7f38b9965a73b71210b9b6213bcdae5a0ed7adb1ba19abe7c392abe60cd3a4a4584aa3cadf7ea0a3878d95b1f37290c14e078c75936087a198527d7a4f2c7cbc64d57bbcf7f87220ee19721a0e6b6eaec56c6e9cfbfe6b69b9de67b02c5964803cb064774f59646b093c6085fd585f1c9fbc5de930955204903b4b11270d47d0e34d44f65daf3e29456d365b989035b99190321fc6b12f2285752e716b0e2c690e3e2a39445f29d6492c233de51b20b6c2f519915864162fb28f0bd32a630882b9170794ed700466d66f0114de3f
  | 6, 1 => 0xf76ec4dd
  | 7, 0 => 0xfb022fceef1d8f74e20f5ce8dd5a9d66d37497c9ce5d6c26caad8994c4b9451aafb03a38a95904f9a6db6515a17fd5a89f0900429eb586be9ea5623e91edaff88ed5037677c76deb6b3ea21163fab46e635d6ed14900c2cb407e18383b20f4e134e3af232cdfff61183a16db01993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaa00000000000155555555555555554141414141414142222222200000000222222220000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402aaaa2222aaa8000282820202828000055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa00000000000155540000000000015554000000000002aaaa2222aaa80002aaaa2222aaa80000000111155555555000011115555555500aa00aa00aa00aa00aa00aa00aa00ab55551110000000015555111000000002828282828282828282828282828282800005555000055550000555500005555
  | 0, 2 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa4444444444444444444444444444444400000002aaaaaaa800000002aaaaaaad5555555555555555555555500000000aaaaaaaa00000000000000000000000155551111555511114141010141410102222222222222222222222222222222200000000000000005555555555555555
  | 0, 3 => 0xaaaa888888888888aaaa88888888888955551111555511115555111155551112a802a802a802a802a802a80000000005555550055555500550055005500550088888888aaaaaaaa88888888aaaaaaab55555555555555555554000155540002aaa80002aaa8000000000000000000000001111000011110000111100001111
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000000000222200002222000022220000222244444444444444444040404040404040aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a155555555540154015555555400000002aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000
  | 0, 5 => 0xaa00aa0000000000aa00aa000000000155555401555554015554000155540000888888880000000088888888000000055555555555500005555555500000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000000000001414141414141416aa828282aa828282aa828282aa8282855445544554455444444444444444444
  | 0, 6 => 0xaa88aa88aa88aa88aa88aa88aa88aa8955551111555511111111111111111112a802a802a802a802a8000002a80000055444444554444445544444455444444aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a155555554000000014141414000000002aaaaaaaaaaa80002aaaaaaaaaaa800055555555550055005555555555005500
  | 0, 7 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc708615440c20405
  | 5, 0, 0 => 0xa0c218050040c248050ce08614061031c219160c70891406010283089500f089140500d382240510d0c2180600a0c22405003089300500a0c92c0500a0892005
  | 6, 0, 0 => 0x1011e0c2258010374944060101032512d8010370944061031c225101c00c225b54060002830890140404089448600468225165801030896006010103086458010f08944060040c25d101804040c2256600308915501805030894536
  | 6, 0, 1 => 0x40c2185018050308914060030974550180102248940601e0c2255018010308690060040c28d1018010d0c2240610338219101c00c944b5406002251215018088308944060040e125181800c219154060047c308901800c22565406
  | 6, 0, 2 => 0x300ef251018010225620060100c2251558012e08944060040c226d018078a0c224060040c21960180b0308944060040c2ad10180103091a8060040c914b0180103a424406004283089018010224520060040c226801801279894406
  | 6, 0, 3 => 0x40f52510180103d02240600478324b018011e0892006010103089158010944b200600478308601800ce08914060040c644b01801030896c060040c2cd101801030b2440600408644801801032562c0600a0c22510180c4e0894406
  | 6, 0, 4 => 0x103089d806
  | 7, 0, 0 => 0x10384225101c40c22510197c040c225101c40ce089440711e0c225101c00c2251540610308944081c468308944071270c225101c04040c2251610308944801f810308944075040c225101c40c22512c07103dc225101c011e0c22406
  | 7, 0, 1 => 0x40c944b018010225120060040c219101b110308944070040c225601840c2279440710308945501d010308944071030894404dc40c2bc944071030a625101c01030891406
  | 8, 0, 0 => 0x1030894406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
  | 6 => 46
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
  | 0, 0 => 0xfffffc00000003fffc0e0cf0f390000e070c00003f003ffff000000000fc003fff0000000ff0ff03e000000003c3c03fffc000000000
  | 0, 1 => 0xfc000000000003f000000000000fc70ffff03fffc0e3cffffffffffc03c03f040003f1c300000e3e003833c3ce7fffc0fff0003f
  | 0, 2 => 0xe3ff03833ffffff18c7e3c3334a03ff00003fffffffffffff00000fc0000000000000e700000f0f31039ce070f332d40003fffffffff
  | 0, 3 => 0x39cfc70f332d40e73f1c3ffff5000003fc00000000000ff0ff03e03ffe070fffffffffff000fffc000000000000003f18c0e3c0000a
  | 0, 4 => 0xfffc3ffff800000000ff000039c0070c000d40e700000c0c31e3e003833c3ce7f003ffff00000ffff03fc3fc0f80000000000000
  | 0, 5 => 0x3fc0000000003f000fffc0fc001f8f000003f003ffff00000ffe003833c3ce40003f1f30f0c6e3e003833ffce40e7381c3cccb5
  | 0, 6 => 0x39ce3fcfff2fc0e7381c3cccb5000000003fc0000e7381c3ffcb5e3e003833c3ce7f0000e0c00000fc00ffffffff03f003ffffff03e
  | 0, 7 => 0xffffe070f332d7fe73ffffcccb5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff6ebfffbbfffedf6ffafff2610e0f1d11047f843ffff55511914afd263fff0122952ff0ff03eb75ab5d3febf47fffe4922aaaee
  | 0, 1 => 0x914afd263fff024003f49855500b75afdf7ffff4527bc0820aaaeeb75ab403c03f06d843f7df55511e3e027937c3ce5bad40b670003f
  | 0, 2 => 0xe3ef27937ebfff618c7c383334a01ef00002aabbbffffffffffffffe109248800002df7ad74ffaff5279ce0f1f332d40001b6dd55511
  | 0, 3 => 0xb79cfdf7f776d6df7bf7dfffff548a54bfc3fc0fb67bf6ff0ffafe27ffe0f1fbbbfffffffdbafffee914a90002aab01208408200000a
  | 0, 4 => 0xd9effffe3ffff800012490ff000269400d1c000d49e728347c8cb5f3eab7937ebfe7fad7ffffff53fffffdbfcbfebf922940920aa02e
  | 0, 5 => 0x48004bfc15404367bffdb8fffeed8001f0e044403fd6bfffffffd1fff0b7dbfc3ce40001209005000e3e06fb77ffce5bef78be7eecbf
  | 0, 6 => 0x6fbdebfdfff2fedf7bc3c7eeef548a54b6c3fc0b89e73a7d7ffcb5ebe527db7ebcfff842df6f50511ff5affffffff47fad7ffffff53f
  | 0, 7 => 0xfffff2f9fbbbfffe73ffffdddb5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
  | 5 => 4
  | 6 => 33
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xded29cd969bc4ce84ff526e7472e9124
  | 6, 0 => 0xfdfd1678efe33546e165d964e0379701df64ab5bb7ad71a7b6958f96affe837ba419e3218d730a098bcd310f88e6c6878870eb7678a8109f74da41bc6806fd8b672c3e1666e4770a59c88df7567c2955556cd20e535ce449417f3fa53ae8338a3238b51c2f0393302cc3c19828dd5a3c24038aed1ef183e11d37a65c14e06d24135a9b85
  | 7, 0 => 0xffa47019ce630649c9dcc0d1be7047f69629d1cc8a8e20287d9312507435522360b05f565f44859754c670e045cf79b544996c482faee1db2ebb9d352788069917d70c3014e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300400000610000028400000e100000484000081100000000040000000000084035081200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x29326487325133232393348276354321
  | 6, 1 => 0x5
  | 7, 0 => 0x2223222232222332223
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (36, 52), (37, 39), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 76), (68, 84), (70, 71), (70, 78), (70, 86), (70, 102), (96, 98), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 96, 96, 96, 97, 97, 97, 97, 100, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 72, 73, 74, 75, 76, 77, 46, 78, 47, 79, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 38, 98, 39, 99, 38, 52, 39, 53, 101, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 72, 80, 69, 73, 81, 74, 82, 98, 71, 75, 83, 99, 69, 76, 84, 71, 78, 86, 102, 98, 104, 112, 99, 101, 105, 113, 101, 102, 108, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [106838170816616, 49664340877862, 47413274497080, 110076475230288, 73886844995682, 77147061965128, 106846625351781, 56209350740024, 106838068971619, 55071201248550, 56260905945144, 77095421429072, 77061028333648, 77099817259084, 56269091644980, 73955430245960, 47413272732198, 49612344152116, 110171838042164, 73887047501904, 56209367516474, 46240748487974, 56209367516468, 73852487280226, 47413320896568]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 101
  | 7 => 495
  | 8 => 372
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe2164e00c9b29c55b55367b39dc779df8944d80986e49e484214eef3346af4992c4f53d9
  | 6, 0 => 0xb57adba9b19bac48b191fe91b04f7254acbd00afa6b3a0d2a19000029fe0fe6c9f12c5179bcc63779bbb83259b129c3799ddd74f979f69a096f7659592ca6bbe912efd018cdb9e198b73deac8b0cdaa27ff3c7527ebaf18e7dd712257c5f610b69993266638281675ce93aa85cb7d2775c7c36515c6a7252594311d45904213b588ad8a0571863ca52a5068e4f35e6764ec126b24c5f4dac4c1e5663488a93834835794b477516ce3701c3713699b292357e178c343670693278658130d2264f2ec17a0f2ce5dfa02a8b95a62a3aba8424d077511f3e2cc317761be61406c3b0109b4c5b101026180d3fefbe0af391120920e84b0514166e047e0c7b0068aad9
  | 6, 1 => 0xfd51964ff8bbf7e0f661ade6f57f88b0f5299c4cf3e6f9fef228518af1695614ef640354eea3a0d7ebd191afe770c23ee5bbe651e3ecf5b4e302c866dff74e0edf7e3c8ddf4548b4de1b51dbda3af9c1d8b869add63905ebd43346dfd3521977cff64b37cbc95160ca35382cc964491dc8ecea96c70c031dc564f4c9c260a681bf9dc66cbdbf3211b9a766e0b8926bbcb74d1ce6
  | 7, 0 => 0x22cbbd5722b8d0112290d0282180fbc12175bda520ae55402078117a1ed15e401df8bd821d5524821c8bd1f21c71e4881c4519d01afada8817e67a60179f56e017737659165248d915e1007b15192c5f14e9bf2214415da4143cdd421385109f132f3bae124b489e115ba47c115b715011333a971130d95410c2f505106f59aa1019022e0ff995ac0f5e0e0a0ef3b7fd0e9ae28d0e1b81cd0e150fb00dbeb8340ccb350e0c902a490ba052fb0b9faaee0b6c7e5f0b37ca880a8910280a8682730a35e04f09e815d9098f4acd0940c2920920e84b090bc326089e3b37089a90f1080399df07b3f6a5079bf50804dec94f01520e1400bd3370008cadbf003959e7
  | 7, 1 => 0x3cbfba833c766e513c2e3a943c0f48883b3596cf3a52722a39b6d15139ac2e7f39920fad39732b50390fcfdc38c026b3389ff05238087fa7380140bd36c9134d36c2c61036b585e2357a787a34dbcbf6346607f833ca805633444f00328181fc318250eb30fc9c9530ea0506300cc5472fa77c282f8cbdb42f3605002ea2529b2e5488252de1a7bd2dc3a2622d9751912ce16d0d2cc663a72cbc7aba2bf013192bba257a2b4a4e4f2ae8826f2adb17f52a6230c029e34875295b615628e7344628c575b7289969d027daf619263daa722634f4c42604191425fe02b425b64e9e251ff9a0250a13752501d77b24fedb7124eb1351246cacb823daaaca22e559d3
  | 7, 2 => 0x5cef65475c6f06355bf9ce315bb5aa935b2f385c5b21f82e5b0e716459e6eac6593190ac57c9f3e256e1778d55bcbfe7559d2137556ef3b35566d9d955451b4a545a9bac54357bce53fe502252b2bba45283bea751f3d5ae504ae19a500285444f9b58fd4ed3e7264df097a04dec75334de6d4564dd685064daf738d4c83a5fa4aa2c1a44aa167104a43093d498c6bec496638ed494dc8ea491384b748471d164835794b46f2ed0e465d576145553f8844ef18ca4387f5ca43607b69434e2aa4428bfec1426a40324267da7941e8299341c1df4a41c196ce41af5a81417fc09440f8443e40bc82d5400d907f3f674cd43ecaee313ea9a69d3dab0aa53ced208a
  | 7, 3 => 0x847892e4833473b6830d852c82c1fb1882649a20817ed1328150ff1980fa3ff280b06233809451947feaedc87f0c73637ebd748f7e8f65687d2405427c5f610b7c0960437bb1906c7b205a2c79bc33b478bfda4378804a33786ac26e78632f64769c8be573cf131872b1571272a5a685721be5d97217918371b6386670d40c7e709b34bc708c04e06e93a4626d47ea126cf638bd6cf2899a6c5f0b096b34f9f16b04a4196addca8969bac9776963e908691af03b6782860067607f7d66ecf7c466e9484066e0d04a669225b265fb578f65b31ead63a10d95630a18df61e3f17d61a561285f543a115ed23b835ec9502f5ebee4765e84028c5de5ef405d7c4228
  | 7, 4 => 0xa7beda6da73ee2d2a71f4004a690a317a610798ba5ecd2b1a5eb437ea500c3e0a323c780a1bba7cca0c97d869fc463059e27bfa99e1e2fe69d0baa739cc9803f9cc227399c6284389c3d3e8a9a8db0ae9a552cae9a091a5599dcb4f3994f0535991dcefd98deb09c98db660998aede1497826af997258909971b8fdd96ec295d96c38503965f42d8960ed42695e6026195cf48e8949e925d93e5cbe991d10b0191c74ca491c5569d9162ab09913fc5b2910866ae90fc68cc901e67d38f89be728f7116658f5a87fa8dc931fe8c1c911a8b7705418a0358c089bec81f89b5f810896f143e88de689b884a06e787ef607b8775b44a875bae1686d2dcde8639d35d
  | 7, 5 => 0xc7dd3481c56630fac55a2346c5186684c47e3942c465a25dc3ec82f8c3d27677c3abf1b9c39b3570c3246cf4c2dee86bc27ca925c222162cc1cd4310c17e92afc0c99b53c0659019bf7ad17dbcb499b3bc389642bbc864ccbbc3745abaa00935ba83e1f0b94cd0e8b8d0c4b4b7fe05cdb7d46b43b7ca9ea0b7b5fe2fb6a0808bb656e819b633bef0b62f0854b5a3bbd3b574d8fab55bb435b4b230d2b48a66c7b363f10bb3296dc5b30d6536b2e6f780b2b322e4b1ea7882b12eba5eb0c05a58b0040d53afe89d7eafa095e0aefc73eeaeac7f4fad3007c6ac65e7a8ac5bd2c7ac523555ac2d1129ab739c09ab1e6490aa2b5d25a8c8c70fa8701c16a85d9abc
  | 7, 6 => 0xe603d098e5d3c32de5abbc3ae592816be5784610e5661d35e4d20265e435a3c2e302c866e1db59c8e1a4f3d6e16b748fe163807ae14b4c39e0a5088ee0a04c60e02fe6a6df669d13df32c877de50faa1de409382de096a95ddae5ff1dd7740f2dd3d3700dd2b985edcc11cffdc40dd8fdc203b73dc198727dbe64988db12bdacd969bdaed8b3a6c1d7f3419cd62b2b33d600ba5dd4550fcad41d58d6d411b917d40d082cd275bea4d240b5b8d15ac8aad0e504acd0497d0ad045cd86cfe00e55cf007eb0ce9b3c12cd7b9949cd2dcdf1cc8bc1fbcc669e25cc57ed5fcc280a1fcb214f4fcb03894ccad384d9ca377e7bc945605bc8ef08dfc8c84686c8b0bf57
  | 7, 7 => 0xfed42663fc792c06fc72b043fc5fb3e8fc5978d2fbb044bdfb3de12afa979d7ffa6d2ca9f9fb3edcf8e643b8f8b68fc1f8718d19f8201143f7ae3510f7a0f4e2f665e77af64bfdecf638aeeaf4f61812f3e65ab9f35b4d31f1ee5b8bf1e5d68df0521c0aef2e535aef189e53edc280a3edb1d2a7ed861738eccceb03ec1e805eec1a55b1eb477ce2ead19e9beab89a10e9d2a346e984d8d0e97db2a0e956365ee8975068e7911db5e734cc23e6c96669e667405ce63288d7e618b202
  | 8, 0 => 0x33af252d3380ffa73320e7c3316461b030f8a7682f822b562ecb0af82e8161812de250752dba14ed2d9c2f0a2d3767d92c6d94d32c54b4db2b61d0852b1fd4852a23fcd82a134ad929cf964b28d33cda26bb18582603f20d25eb3ab625050bbd24582c8420d53b2f20d44a152073dbac1d29cf891cf51ab41ca7503e1c92f1f71a69146e19b0ffe6198c707319056fde17f479d3179e92531634e8be14e4c63814d8760713e03d4013c77ffc13525e1412afea6012034bf41134d98b10cf47f7105fae6e100673930f6354fd0f4b63b70c7be21b0c5d09e50b0609310b006cfe090539cd07778738072f7f9a039fa6b5030285c302c61e3b0207384501203cb5
  | 8, 1 => 0x5f9283995e76f40d5e46c38d5e2929975e10b92b5d220a4f5cf92bd15cd9d4965c09abb45bbbe13e5b5f44915b104e755b0a368f5b0107145a3189ca59e3bf5458afec955863acf8582b812f56bc14ea52f4ce4052da947052c7434052307e335184b1504fd860234ef8d9b44b7de2204974c04748c49ed0485d335648262bfc479eb2bf4763d5124750e8494747e7a84729fcca46a7880d454ab35b451c491b44a1f912431145a44210a9cf416b83fa4129e34b411db98440cb005240c24e1740bb73744005044c3fb6052e3f2f8ff33ea9d6383e70b6583ab9038339a40a08394fb8b438bf936638b59803379bce513758d8c13670394335ca05f63415ef49
  | 8, 2 => 0x82912c5380761e00805cdfa18028538a7f4e6f717e64327c7e439ce07dc3de7e7dbe67387caee35a7c9d6db97b6994847b4f81ea7adff66a7a915ed17a55ec897a4a86af78bbf1df781bbe887806fb347761408c75f5044775ae762f74e40e3c741e5852741abbac73e2a59b73d65445739aba4d7289c442728000f8726fb1a871219ea56ffb47d66f3bee466deb298d6ddf9bf86dd68e346d7021b16ccea5ed6b6945db6af684036aad1ab569f477736990f250694327da67fe436467887f6666ecf7c46633c4bb65a3f96a641f14036342d33f632f3cb562fb68196256236e61c4ca0961aab76f619d587e6176ff9361437d3a60de9ed75ffebdc45fe8db15
  | 8, 3 => 0xaba72f48aaab0016a86d7689a7451c10a6ca2c42a6132c8fa53e5d47a3a5a005a2dc573ea2856c09a23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9fc463059e7fde839d74f3089d5b548d9d4346a79cf57c319c702a6a9b35b8879a1ae87b99f3538199563c299953801d9856c76d973ed5bb973ed327971b78fa961097e3943c37c093ef512a924c0e4491e15be4913b1839909eb9969016997d8fd5b8278f76f72b8e53f6198e51afca8e446f9c8e2a5d028d0962348ca08ee28bf9ac1f8bf8ef468af699a08a31c0758a2c30a988895147873abcfc873a781286b12f5d869920c38679d8ee863e8dca85d3cf8784554d618379858d8335bccb
  | 8, 4 => 0xdb929384db6181a4da67937ed980a4dad92f797bd90dbaecd8233b4ed76b586dd7575791d744e4e4d64c5e49d5712a83d553ab03d4f48d21d4289873d303e22ad134612bcf7e006acee4c0d7cdfdc547cb9ed109cb510693cb4a5d35cb29cfb9caa8a944ca5fb61ac9c2ec3ac954b4f9c93813c2c8056c20c57e8c6bc50d2899c4c3a943c4852277c2938dd3c2797b39c24a4dcbc2054b3fc1c7c6d9c15b53dbc01f313fbf45b7d7be9151c1bceb6dddbcd86f7ebca76cc7bb004d94ba7e2584b9344ae2b8a6039ab7f3667ab6e81122b63c66bbb574d8fab3a73663b2f97e81b2eae545b270e6dfb1b9b89cb1835a13ae0840e0acf5c393ac857047aba938e9
  | 8, 5 => 0xfe1aa226fe120a71fcfd74c7fbd7cab9fbb7c077fb615ed6fa3b72c5f9eda84ff8213c27f81e769cf7705476f5d284e5f4eb2b32f4e5aef1f4d26aa8f3af6996f2d80fa1f2301733f1551f9cf0c136c1ef463ff4ee4e9137ee43f5cfeb9a0147e956365ee8975068e7a23e5ee7489cb8e715d5c7e6c9add1e6b6c017e6666fb2e60659a2e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e144e1cae0d994a5dffc3c88dfae7212df80c0bcdf7e4a35df333469deea97d0ded08536dd2676c2dc63cb42dbfc84aadb9cc1d4
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c45d8fa7c2f82f95b777c4cfb398956eb34acaf8aa83b7fa904481bd85e9baae7be7163e4d8b8bdc4328eb0136c21e2330be63352efa42272a92cbe419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffcccc00000000ffffcccc00000000ffff0000ffff0000ffff0000ffff0000f0f0e0e0a0a0a0a0f0f0e0e0a0a0a0a000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000550055005500550055005500550055f0f0f0e0f0a0f0a0f0f0f0e0f0a0f0a000003333ffffffff00003333ffffffffffffccccffff0000ffffccccffff0000ffff000000000000ffff000000000000f0f0e0e0f0f0a0a0f0f0e0e0f0f0a0a00000ffff0000ffff0000ffff0000ffff
  | 0, 2 => 0xfffff0f000000000fffff0f000000000ffffffff00000000ffffffff00000000ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0c0c000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0000033330000ffff000033330000ffffffffccccffff0000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffff00000000ffffffffffffaaaaffffaaaaffffaaaaffffaaaaffffffffffff0000ffff0000ffff00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00cc0000000000fff0fff0fff0fff0fff0fff0fff0fff0ffaaffaaffaaffaaffaaffaaffaaffaa00005555000055550000555500005555
  | 0, 4 => 0xffff0000ffff0000ffffffffffffffffeeeeffffaaaaffffeeeeffffaaaaffff0000ffff00000000ffff0000ffffffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffff00000000ffff000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffffccccffff0000ffffcccc00000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
  | 0, 5 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00cc00ff00cc0000000000ffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0ffffccccffffccccffffccccffffccccaaaaaaaaaaaaaaaaffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc00000000cccccccc00000000
  | 0, 6 => 0xff00ff00ff00ff00ff00ff0000000000f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0ffffffffffffffffffffcccc00000000ffffcccc000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffaaaaffffaaaaffffaaaa00000000ffff0000ffff0000cccc0000cccc0000ffffaaaaffffaaaaffffaaaaaaaaaaaa
  | 0, 7 => 0xffffffffffffffffffff000000000000ffffeeeeaaaaaaaa000000000000000033333333333333333333333333333333ffffeeeeaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffffffeeffaaffaaffffffeeffaaffaaffffccccffff0000f0f0c0c0f0f00000ffff00000000ffffffff00000000ffff
  | 0, 8 => 0xfffffcfcf0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0cccccccccccc0000cccccccccccc0000ffffffff0000000000000000ffffffffffffffccff00ff00ff00ff00ff00ff0000001111555555550000111155555555ffffaaaaffffaaaa0000000000000000
  | 0, 9 => 0x33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafccccccccffffffffccccccccffffffffffffffffccccccccffffffffccccccccffffffffffffffffffffffff00000000ffffffff00000000000000000000000000000055000000550000005500000055cccccccc00000000ffffcccc00000000
  | 0, 10 => 0xffffffffffffffffff00ff00ff00ff000000cccc0000cccc0000cccc0000ccccffffffaaffffffaaffff0000ffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccccccccffffccccccccccccffffccccffffffffffff0000ffffffff00000000ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88
  | 0, 11 => 0xffffffff00000000ffffcccc00000000ffffffcc00000000ffffffcc00000000cccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffff00ff000000000000000000ffffffaaffffffaa0000000000000000
  | 0, 12 => 0xffffff00ffffff00ff00ff00ff00ff00ffaaffaaffaaffaafffffffffffffffffff0fff000000000fff0fff000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaa000000000000000000000000ffff000000000000ffff0000ffffffaaffffffaaffffffaaffffffaa00000000ffffffffffffffffffffffff
  | 0, 13 => 0x33333333333333333030303030303030ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000fffffcfcf0f0f0f0fffffcfcf0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffff0f0fffff0f00000000000000000ffffffffffffffffccccccccccccccccffffccccffffcccc0000000000000000
  | 0, 14 => 0xfffffcfc00000000fffffcfc0000000000005555000055555555555555555555ff00ff55ff00ff55ff00ff55ff00ff55ffffcccc00000000cccccccc0000000000003333000033330000333300003333000000000000ffff00000000ffffffffccccccccccccccccffffccccffffccccccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 15 => 0xffffffccffffffccffffffccffffffccffffccccffff0000cccccccc00000000ccccccccccffccffccccccccccffccffffffffffffff0000ffffffffffff0000ffff0000ffffffffffff0000ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffff00003333ffffffff00003333ffffaaaaffffaaaaffffffffffffffff
  | 1, 0 => 0xffffccccffffccccffffcccc00000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0cccccccccc00cc00cccccccccc00cc00aaaaaaaaaaaaaaaaffffaaaaffffaaaa33333333000000003333333300000000aaaaafafaaaaafafaaaaafafaaaaafaf00000000ffffcccc00000000ffffccccffffeeee00000000ffffeeee00000000
  | 1, 1 => 0xffffccccffffcccccccccccccccccccc00003333333333330000333333333333ffffffffff00ff00ffffffffff00ff000000000000000000ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffccccccccc0c0c0c0ccccccccc0c0c0c0ffffccccccccccccffffcccccccccccc
  | 1, 2 => 0xcccccccc00000000ffffffff00000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffffffccccffffccccffffccccffffffffffffccccffffffffffccffccffccffccffccffccffccffcc0000555500005555ffffffffffffffff00003333000033333333333333333333
  | 1, 3 => 0xffffffffffffffffffffaaaaffffaaaafff0aaa0fff0aaa0fff0aaa0fff0aaa0f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffffffffffaaffaaffffffffffaaffaaffaaffaa00000000ffaaffaa00000000aaafaaafaaafaaafaaafaaafaaafaaafffff0055ffff0055ffff0055ffff0055ffffffaaffffffaaff00ff00ff00ff00
  | 1, 4 => 0xf0f00000f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff000000ff000000cccccccc00000000ccccccccccccccccffffccccffffccccf0f0c0c0f0f0c0c0ffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffffffff3333ffff0000ffff3333ffff000000005555000055550000000000000000
  | 1, 5 => 0xfffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcfffffffff00000000fffff0f000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffffffccccffffffffffffccccffffffccff00ff00ffffffccff00ff003333333333003300333333333300330000550055005500550000000000000000
  | 1, 6 => 0xcccccccccccccccccfcfcfcfcfcfcfcfcccccccccccc8888cccccccccccc8888ffffffffffffffffffaaffaaffaaffaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccccc0000cccccccc000000000055005500550055fffffffffffffffffffffcfcfffffcfcfffffcfcfffffcfc
  | 1, 7 => 0xffaaffaaffaaffaaffaaffaa00000000ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00ff00ff00ffffffffffffaaaaffffaaaaf0f0a0a0f0f0a0a0ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff
  | 1, 8 => 0xffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffffff0000000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffffaaaa00000000ffffaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000000fff0fff00000000000005555555555550000555555555555
  | 1, 9 => 0xf000f000f000f000f000f000f000ffff0fff0fff0fff0000000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaffffccccff00cc00ffffccccff00cc00aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 1, 10 => 0x33333333303030303333333330303030ffff0000ffffffff00000000ffffffffffaaffaaf0a0f0a0ffaaffaaf0a0f0a00000ffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff0000000000003333000000000000333300000000ffaaffaaffaaffaaffaa0000ffaa0000
  | 1, 11 => 0xffffff00ffffff00ffffff00ffffff00000000000f0f0f0f000000000f0f0f0fccccccccccccccccfffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffffffff00000000ff00ff0000000000ffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff
  | 1, 12 => 0xfffffffffff0fff0fffffffffff0fff0fffffafafffffafafffffafafffffafafffafffafffafffafffafffafffafffa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0f00000000333333330000000033333333f0f0f0f0f0f0f0f0ffffffffffffffffffffffffcccccccccccccccccccccccc
  | 1, 13 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffffff00000000f0f0f0f00000000000000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffcc
  | 1, 14 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffeeffeeffeeffeeffeeffeeffeeffeeffffffffff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000
  | 1, 15 => 0xfffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0000000000000000000ff00ff00ff00fff0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000
  | 2, 0 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x401818120050200c0c0d00280c0c020600140e04018180aa0b050181200502018040800281c080303009408030301400a040180802005
  | 6, 0, 0 => 0x1c0606028543ec000f00c0c0f060018000607840100c003000081d0303c200060000c0c100e03000c000200c360f080018000401868320f00300008030303c300060005c16060784000c00038580c050a8218000401818281000300008030304c200060001c08030303c20c00050181e100900180004088181e1000300008030303c1c006
  | 6, 0, 1 => 0x1c08030c8181ec00160103c06078018002b0200c0c020030005404018181e0060001c2c03030a42ac000389008030303d80016018142a010030000c0f140404e0060001006060807000c0013010060607801800160303c2a1012b00048040183c020060002c46060784000c000b00c34220a80180021018181e100030002c030d0802a006
  | 6, 0, 2 => 0x9008060782000c001c0181e1508001800240200c0c1c0030005e37078a0200060001c2c03030d82ac001a80c0c0f080d18002f030cc501000300006060784018006000c80606078a000c00020181e310800180021178181e100030000e040183c20016000c05e06078a000c000200c5c0f080018002d018181e150830002c2b018180a006
  | 6, 0, 3 => 0x1c2c030285402c00038580606028f5800070200c0c100e30000e0b050181e1060001c5e06078a020c000b0180a150400180004018181e3c0030002c0401818040060001006060780076c000200c201c008018003a0200c0c0f0030000637198a0200060b00c0c0f1c84000e000200c32060e0018002f078a020010030005e190303c50006
  | 6, 0, 4 => 0x1006420784000c000b02c060604801800240200c0c02003000060f08004180060000c32060783000c00020bc0c0f0800180004018181e4100300008030303c004060002c7e060784000c00018180a150f801800070b0ac060602b00048030303c18006000100606078007cc00038103c030303d8002a03810060607b0000e040303c20086
  | 6, 0, 5 => 0x785e06078a000c000200c0c020a80180004018188e10003000160a030403800600098160a0303c00c001781850100e00180004018dc1e100030000e030303c200c60001c2c03031182ac00120100606078018063f031141e280838005e0607910200060000c0c0f0a84086c00038580606028a18000401818661000300000040181804005
  | 6, 0, 6 => 0x2c2b0181804006000103c030307000c0002018201c04001800072400c0c0f083000162f0303c20006
  | 7, 0, 0 => 0x580c101e870100070005832060a87010007000580606078409e007000580606078a000407000000e04018181e1060000c1e4d080043e0070001006190303c2a007000580606078549c0070012c060614040380070001c2c03030cc2a10700058482b018181e0070000c3206079343e0070013008030303c200070012c5e0607854204a70000c1e28080043e0070005806060785492007
  | 7, 0, 1 => 0x12c3c030303c50007000580c100e020ac007000580803030403800700058aa030303c2a0070001c2c54018181e15700058160a0303c20007000582a100e004100070012c0c0f140401000700010060f0a84002007000583c03030f4380070005806060a870003b70000c0c0f298403e0070014806060a840380070005806060794420007000585e06078a02000700058060607854a0007
  | 7, 0, 2 => 0x58081e018181e0070001c0606078a0201f70005806060a840b800700058080607840100070001c2c031b83c2a1070000c0c5b0a8403e007000580606078f41c0070000c0c0f0a9683e0070012c06060785420597000583c06078f4100070012c16030303c20007000580c0f0a820003b700058060607854005870001006570303c200070012c060619854204a7000583c030a87002007
  | 7, 0, 3 => 0x58060607854006370001c2c030303c205670001c08030303c2a1070000c0c0f14040c400700058a8030303c500070012c060607974204a70000c140614040380070001c060607934201f70012c063707854204a700058561e018183800700058c20303054380070018096030303c2a107000acbe030303c20007000585606080701000700178060607854200070001c2c030303cba107
  | 7, 0, 4 => 0x580667078407a0070000c32060a8703e007000580606078f4300070000c5e06078a0200070001c2c1e018182a1c70012c0606078407a4a7001982c030303c2a0070012c06190303c2a4a7000a80e16018182a1c70000cca06078a0200070005856030303c1c0070005858030d0642a0070001c2c03030142a007001902c030303c2a0070001c2c060a84038087018280c45078a020008
  | 7, 0, 5 => 0x640c0f0a8203e0070001c2c030303c2a0e7001b008030303c20007001ac08030303c2000700058060622854206a70000c2a100e0043e007000583c030303c880070001c2c1e0303c2a08700058060f0a8043000700058061a0c83c7a0070b00c7e062283c2a108000a80e160303c2a087000580c0f22040100070012c060f0a840024a7000580606079a4206870000c0c101e8703e007
  | 7, 0, 6 => 0x585e060a84038007000580c2808070100070005806060a8700040700078060f0a8043e007000181e10041583e007000100606078403e007000583c030303ce00070003c2a10008203e0070001c2c71018181e107000780606078f43e007000580c0f38040100070000c0c0f0a87c003b700058060607840de0070005856030304c2000700058dc06078407a6d7000181e101e8203e007
  | 7, 0, 7 => 0xb02c06062283c2000800058060607854ec00700058060f26840020070005856030d0641e007000580c0f0a8200040700058160303040380070005806750303c2a007000ac0606080703e007000584c0b018181e007000580606079d020007000583c03030a0380070005806190303ce60070005856030303c300070000c0c0f0a840e40070005806190303c9a0070012c56030303c204a7
  | 7, 0, 8 => 0x1c06060a840381f70001c2c033383c2a10700058161e018181e007001e456030303c20007001e02c030303c2a007000ac3c030303c3e0070005c0606078a0200070001c2c030303c2a187001840606078543e007000580606078a01c0070005816060784010007000ac0c0f080203e007000583c06078a01000700010060607840e6007001dc0606078542000700058060f08004e6007
  | 7, 0, 9 => 0x1006062283c200070001c3c030303c2a1f7000580606079f820007000a80e030303c2a1f7000580606079f420007001f0140607910200070000c0c0f220403e0070001c0c0f0a840101f7000000803030403800600000160a0303c2000600010dc030303c20007001ec0c0f0a840c40070001c2c030d0641e1570005806060784018007000005e06078a02000600058060607854f4007
  | 7, 0, 10 => 0x580606078a0300070000c0c0f0a841020070005806370a840380070001c2c030303c207370012c0606078a0204a70001c2c030303c9a10700000081e018181e00600058060607840240070000c0c0f380403e00700058561d0303c200070000008060784010006002003c030303c2a007001fc08030303c2000700010061a0303c2000700058a8030305438007000580c330a84010007
  | 7, 0, 11 => 0x905604018181e007000580c0f2e840100070001c2c030303d0a10700058dc06078a0206d7000bc0c0f0a8403e007000181e28080203e00700058060f0820c020070000c0c0f0a87c004070001c2c84018181e15700058061a0c83c500070005806190303d0600700010060607840004a700058166e0303c2000700058060607855040070000c0c28080703e007000580667078a020007
  | 7, 0, 12 => 0xa82c030785402007001e4060607840e60070000c4606078a020007000780606079343e0070022008030303c20007000181e4d080203e007000a82c030303c7a007000000e16018180a1560001006060a84038007000a82c03030142a007000590e030303c20007000583c030303cba0070002c0606078403e007000590c030303c2a0070000c0c4d080703e007000780606078a03e007
  | 7, 0, 13 => 0x58dc030303c2a4070001c2c03078407a0170005806060785516007000ac080307840020070005806060a8701c0070000c0c0f0a841144a70001c2c030c8181e3d70000c0c330a8403e007000583c060a87010007000100606079a420007000103c030303c2a0070001006060784000347000ac08030c8181e0070001c2c030303d12107000100c0f0a840100070005808030303c20007
  | 7, 0, 14 => 0x580606078412000700058582b0f0181e0070000c0c0f2e8403e0070001c2c88018181e1070001c2c030303d1e107000580606078411c0070000c6e0f0a8403e0070017856030303c200070001006060784000687000a82c2b018181e007000580c0f0a838100070023408030303c20007001500606078543e0070012c060607a1420007002300606078a0200070001c2c030303c20837
  | 7, 0, 15 => 0x12c0c0f0a840104a70005806980303c2a0070001c5604018181e1070025c06060785420007002582c950303c2a1070005806670a840380070001c2c2b0183c200170005928030303c20687001f01406078407a0070005806060a870300070024c0606078403e0070001006920303c200070012c06060a840384a7002442c030303c2a0070001c2c2b018640c0f70000006060784018006
  | 7, 1, 0 => 0x780c0f0a8203e007001980e16018181e1570001cc816018181e1570000c0c9d0a8403e00700058061a07854003b70012c5e06078a02000700058341907854100070007806060a8703e007000b008030303c2000700270069b0303c2a007000580606078553400700058dc060a840386d70005932030303c2a007000182a100e0203e0070012c3c030303c2a4a70000c0c0f081583e007
  | 7, 1, 1 => 0x580c0f2684010007000580606079687a0070001c2c030303d4a10700058060607a90200070000c0c0f0a84018007000d408030303c200070005806065183c2a007000594406078542000700058060608070e60070005942030303c200070000c0c0f0a8383e0070005806060785400a070005806062684038007000593e030303c2a40700058069e0303c2a007000a82c030303c50007
  | 7, 1, 2 => 0x2ac08030303c2000700058c2030d03c2a007002a808030303c2000700058060607841520070001cf80a0303c2a1070012c0606198a020007000583c030303ce60070005806060785400a87000583c030303c9a0070001c2c030c8181e287000100606078401800700058580b0303c20007000580c0f08020e60070005806060a8414e0070005806062d8407a0070001c2c035303c2a107
  | 7, 1, 3 => 0x2c42c030303c2a0070012c0637078a0200070005848030303c2a007002c008030303c200070000d5e06078542000700058060607ab8200070000cce0f0a8403e0070000c0c0f0a8603e007000583c030303d0a007002b406060785420007000580c0f42840100070000008030303c20006001dc56030303c200070000c0c0f0aab03e0070001c2c03078a02001700058dc670785420007
  | 7, 1, 4 => 0x1c2c030303c2a5a70005806060820c380070005806101e870020070012c06190303c50007000583c030303d12007001f01406078a0200070000c0c0f0a84168b37001b80c0f0a8403e6d7000580c0f4484010007000580606078882a007000580619030f438007001e00e16018181e157000584804018181e0070005806200303c2a0070000c3419078543e00700148060607ac820007
  | 7, 1, 5 => 0x5808030c8181e0070000c0c0f081cc3e0070000c0c0f1404168007000580c0f0820c100070000c0c0f268403e007000581e101e80410007000ac060607841020070005864030303c2a007000583c030303d6c0070012c060f14040020070005926030303c20007000580606078f4003b7001480606078407a0070005806b50303c2a3b7000583206078f4100070001c2c030316c2a107
  | 7, 1, 6 => 0x5806bb078542000700058560308070020070000c0c0f428403e00700058060607ae82a0070005856030c818380070017c06060785420007000a82c0303054380070000c0c0f5c8403e00700058080307840020070005806b807854200070005910030304038007000583c030303d060070005806064784038007001f008030303c20007000583c03078f40200700058060607adc20007
  | 7, 1, 7 => 0xac080607840100070001c2c03030407a1c70000d820607854200070001c2c030c8182a1c700058060607855800070005806bf0303c2a007000580606078557c00700058c2030303c7a0070005856030303c003b70005806062d8a020007000580606078557a007000580606078a0b40070025008030303c20007000ac080303040380070001006065e03c20007000a82c060785410007
  | 7, 1, 8 => 0x1c2c0f0a840020870007986030303c500070001c2c1e018181e3d700058060661054200070001c2c030303c2a3b7000a80e16018181e3d70001ca4030303c2a1070001c08030303c200070001c2c06078407a0870000c0c0f448403e0070001c2c190303c2a087000ac081e018181e0070001c2c030a840380170001c96030303c50107000585e061985420007000a80e16018180a157
  | 7, 1, 9 => 0x1f014060a84038007000585e060797420007000580619030a0380070001c2c2b01818201c70005806a60a840380070000c0c0f0820c3e007000598e030303c200070012c06060785420c670000c1e101e8043e00700058060f0a8418a00700058060607b10200070001c2c1e0183c2a0170001c2c0607840105670001c2c04018181e107000a80e160183c2a0170000c3206078f43e007
  | 7, 1, 10 => 0xa80606078543e007000580606078a0003b7001480606078a02000700058060607855920070001c2c2b0f00c0c0f7000585e06078407a007000583206078a0100070001c2c61018181e157002200606078403e007000a80e161580c0c0f7000580606078f4004070000c0c0f478403e007000580628080700200700058060607841900070001c2c2b0303c200870001d18030303c50107
  | 7, 1, 11 => 0x5806371985420007000580c0f0a8419a6d700058060607855980070001c2c030303c8810700058160307840020070032d86030303c2a007000ac060f080043e007000583c03078a002007000004804018181e006000581e2808004100070005994030303c20007001e4060607854200070001c060a0303c501070005816030c8181e007000ac06190303c3e00700058060f0a80400407
  | 7, 1, 12 => 0x1d2e030303c2a1070001c2c030303ce0107000580c0f0a841a80070000da60f0a8403e00700058060f0a841a40070001c0606078407a1f70001c06190303c2a1f700058060607841a200700058060607840e600700058060607934200070005806d00303c2a0070002c08030303c20007000580619078559e0070012c08030303c2000700058061a0c9142a0070005806062285420ce7
  | 7, 1, 13 => 0x1c2c06078a0200870001c2c030303c2a407000ac060607840180070000c0c0f140411400700058a8030303c7a0070005806d50303c2a00700000080307840020060005806330a840020070001c2c03030a0201c700058c2030303c500070000008030c8181e0060005806060a9683800700058060607ae4200070001c060f0a840021f70005856030303c0040700058061a078541c007
  | 7, 1, 14 => 0x585603030cc200070036518030303c2a1070009008030303c2a0070000c3206078a03e007000280c0f0a841b00070012c060607910200070001c2c0b018181e1070001c56030303c201f70000d4c0f0a8403e0070001c2c1e018181e287000a80e16018181e28700058060607841ae0070000c0c0f0a841ac0070000c7e06078a0200070001c2c2f0303c2a107
  | 8, 0, 0 => 0x2c88018181e1000380006920303c2a100f802000000b00c0c0f4784000e00658583c030303c2a0080001c2c030303c50100040002c036e0181e1508002000160303c2a100436c010002585856030303c200080005806066d03c2a100040000016018181e1041801c00000b00c1e101e80400e004680c0c0f0a8403e008000002c030c8181e3d0038002c030303c2a103980200016018181e4d0a840010000b00c0c0f0a84168008
  | 8, 0, 1 => 0xb0060607854201f004000002b0200c0c0f08001c00160f30c0606078540100026058060f0a84002008000002c2b0183c20010038002c030303c2a100031a000166f80cae0f0a840010000b00c0c0f0a841bc008001302c030c8181e150040000e4b0b00c0c0f0a842000000b0ac06190303c00e00000a82c030303c2a00700058060a0303c203d0040002c7f018181e1508002000dd0b00c0c0f0a840010000b00c0c0f0a8419a008
  | 8, 0, 2 => 0x1482c030303c2a10004000f8160303c2a1004002000164400c0c0f0a840010000b00c0c0f47854200080012c2c030303c50100040000e164600c0c0f0a8420004c0b0ac060607840010000b00cae06078407a008001f02c0303054201c004001c216018181e15080020000003858060f0a84002e000b00c0c0f70054200080005806060785420cf00400000070b00c0c0f080f5c00000385806190303c2ae000b00c34062285420008
  | 8, 0, 3 => 0x2c03078a020010038000e1601a540c0f0a8420002b0200c0c0f0a840010000b0ac060f0a8400200800000f80a0303c2a100038000016018640c0f14001c000726058060607854210000b00c0c0f080f4006d8003642c030303c2a1000400000070b0ac060607841c0016018188a0f38040010000b0ac06190303c2a008001f02c1e018181e150040000e16018280c0f0a8420009603858060607854210000b00c0c0f0a841c4008
  | 8, 0, 4 => 0x39c2c030303c2a100040002c1e018181e150c0020002a03858060607854010000b00c1406078a0200080001c2c032b8181e150840000e160303c2a100400200016018181e1508000d10000b3983c030303c2a0080000c0c0f0a8403e620040002c03728640c0f0a802000070b00c0c1508070010000b00c0c0f0a841c80080005806060785420e30040002c1e01819780f0a802000161580cae0607840010000b019780f0a84010008
  | 8, 0, 5 => 0x580606078407a1f004000001601818b61508001c0016018640c0f0a87c010000b00c0c0f0a841b00080001c2c2b018181e150840000016018181e152d001c006b0b00c1e1508004010000b00c0ce90785420008000580606078407a080040002c031f8181e1508002000e80b00c0c0f0a84001000358580606078407a00800058060607854208a004000d616018640c0f0a802000070b078060607854010000b00c329b0303c2a008
  | 8, 0, 6 => 0x12c2c060785420080040002c2b018181e100f802000161600c0c450a840010000b00c0c0f0a840005980012c2c0303054201c0040002cdf018681e150800200003032f01e150807c010003585856030303c200080005806570303c5010004001d816018181e1508002000eb0b00c0c0f0a840010000b00c1e15080043e008000000e16018181e28083800f8030303c2a100f802000ea0b00c0c0f0a8400100003858060607854206d8
  | 8, 0, 7 => 0x96030303c50100038002c03031141e101e802000070b00c0c0f0a840110000b00c32062283c2a00800058dc030785420010040000e030303c2a100f80200016018181e15083b4010000b00c0c0f0a841b6008000002c03030407a1c0038000016018640c150e001c00161600c34060a84001000039ac2c030303c2a1080012c2c1e018181e150040002c030303c5010001b6000163700c0c0f080f4010000b1b806190303c2a008
  | 8, 0, 8 => 0x2c04018181e10003800060607854201f002ce000000b03c2a100082000e00000583c030303c7a0070005856030303c20730040000016018181e15000edc00002900c0c0f0a84000e000b00c8a0f0a84002008000002c06078407a080038002c030d0181e101e80200016018181eee0a8400100000058320607854100070001c2c030303c2a100fc0015616018181e1508002000600b00c0c0f0a840010000005806150807002007
  | 8, 0, 9 => 0x580606078a020080040002c03328181e1508002000161580c0c450784001000358580606078a020008001302c0303054201c004058060a031141e1508002400160183c2a100080095000000585603030403800700058060a03054201c0040002c2b3700c0c0f08002000165800c0c0f0a840010000b00c320607854003b8000580606078407a002540002c030c8181e150012a000000b078060f0a80400e00000580c0f08020ac007
  | 8, 0, 10 => 0x59be030303c203d0040002c030303c2af008002000070b00c0c4507854210000000c1406078a0200070012c060607854201f00400098160f00c0c0f0a802000000385806060a84038e0000058561e018181e007000580606078a0201f00400000163080c0c0f0a801c0016778780606078540100003858dc030303c2a108001302c060785420080040000016158181e1004001c00163f8ac060607840010000b0ac061a0303c20008
  | 8, 0, 11 => 0x58060f34854200100400000030303c203d0f801c00160200c0c0f0a840010000000c3206078543e0070000de40607854201f0040002c030c8181e690a8020001601819e20f0a840010000001c2c1e018181e15700058065703054201c004000002a03858060607855c0016018181e4d0807c010000001c2c0607854200870001c2c030d0181e150840002c61018640c0f0a802000dd03858060607854210000b0ac060607840004a8
  | 8, 0, 12 => 0x585606078542008004000d616018181e890800200016018188a0f14040010007081c2c030303c2a1080005806f40c8181e1500400000160181850100e001c0016018182a100e000db0000b00de606078542000800058dc030303c50100040002c94018181e15080020008d0b00c0c0f080f4010000b0ac06060a84038008000583c032b8181e1500400000030785420010f801c00162b8181e15080200100003858060607854204a8
  | 8, 0, 13 => 0x580606078a02000254000f816018181e4408002000070b37c060607854210002600c0c0f0a8403e008000002c0b018181e10003800002b018181e100f801c00000b0780606078a000e000b00c0c0f0a841ea0080000c140607854201f0040002c2b018181e6908002000161587806060785401000000585e060785420007000002c06078a020080038002c030d0181e2808002000000b00c0c0f0a80080e000b05c06060785420008
  | 8, 0, 14 => 0x4018181e100030002c030303c2a100033a0004b0b00c0c0f0a840950000b00c0c1508070100080005858030303c203d0040002c2c018640c0f0a802000160303c2a1004001f10000b0ac06060784000688000000e030303c2a100fb8002c037b8181e150800200016018181e1508001670002580c0c0f0a840004a80001c2c030303cd215084001b2070b00c0c0f0a8420008d0b0ac060607840010007b05806060785420008
  | 8, 0, 15 => 0xc0c0f0a8403e0036c00056030303c2a100f802000160f00c0c0f0a87c0100001819f40f0a8403e00800059be030303c50100040002c060785420080f802000000b15006060785400e000b0ac06920303c2000800059f2030303c2a100040002c6e0303c2a10001b60006b0b078060607854010000195c0c0f0a8403e0080005858030785420010040002c0303054201c0f802000074685806060785421000358580c0f0a84010008
  | 8, 1, 0 => 0x8030303c2a100038002c6e0303c2a1004002000167e00c0c0f0a840010000385858030303c2a1080023496030303c2a1000400000030303c9a100f801c007b018181e150807c01000468580606078a02000800058dc0303054201c0040002c03790181e1508002000ea03858060607854210000b00c4606078542000800058582b018181e1000400000030303c50100f801c00070b00d240607854210000b00c0c0f0a841f6008
  | 8, 1, 1 => 0x3f42c030303c2a100040000016018181e1507001c00000b0780c0f0a82000e000b078061a0303c2a0080005806060a84038002540012c16018181e1508002000030303c2a100407c010005585856030303c200080005834060785420080040002c1e018188a0f0a8020006b018181e150807c010000b0188a0f0a84010008000002c1e018182a1c0038002c8c018181e1508002000160f1b806060785401000000580c150807010007
  | 8, 1, 2 => 0x583a030303c2a10004000f8160183c2a1000802000030303c9a150807c01000018181e15082d03e008001f02c030303c203d004000f816018640c0f0a80200016018640c0f0a838010000b2c056030303c200080005806ff0303c2a100040002c1e018181e150012a000161600c0c0f14040010004e05806190303c2a0080005806060785420007f40002c060785420080012a0008d0b00c0c0f42840010000b00d6a190303c2a008
  | 8, 1, 3 => 0x2c030d0641e150038002c9f0f00c0c0f0a8020001601819f40f0a840010000b00d780f0a840020080000006060a840381f00380000160199c1e1508001c00000b00c0c0f0a86000e000b00c0c690a84038008001b8060607854201f0040020016018181e1508002000002580c0c0f0a84094e166f80c0c450785420009000580619032f01e150040009616178181e1508002000163700d4c0f0a840010000b37c06060a84038008
  | 8, 1, 4 => 0x2342c060785420080040002c030303c2a1000406000070b00c1e150800401000000780606078543e007000585604018181e100040000e16018181e101e802000070b00c320607854010000b0780606079a42a008000002c6e0303c2a1036b8011a16018182a100e002000000303c2a100407c00e00018680c0f0a8403e008000580c0f348542008004000f8161580c0c0f08002000163087806060785401000018188a0f0a8403e008
  | 8, 1, 5 => 0x1c2c03032f01e150840002cdf370181e150800200016018181e1508001f10000b00d24060a84038008000002c030303c20730038000016018181e4d08001c001601818b60f0a84001000468583c030303c2a00800059282b018181e100040002c7b018181e1508002000030303c2a100f800950000b0ac06065e03c200080005a04030303c2a100040002c030303c2a10001aa000073e058060607854210002585806061985420008
  | 8, 1, 6 => 0x585806078542008004000f84b018181e15080020004b0b00c0c0f080f4010002585806190303c2a008001f02c0a0303c2a10004000f816018181e2808002000df018181e150807c010000b41006060785420008000583c030303c2a002040009616018181e5d080020001601a480c0f34840010000b07806920303c2a0080040c2c030303c2a100040009616018dc1e150800200016490181e1508020010000385856030303c20008
  | 8, 1, 7 => 0x12c2c030785420010040002c2c0f00c0c0f0a802001050b00c0c0f0a84001000018181e690a8403e008
  | 9, 0, 0 => 0x3858060607854200080b00c0cbc07854200083e058060607854200080b0b0060607854200080b00d2406078542000846858060607854200080000c0c0f0a8403e0070b00c0c0f34854200080b37c060607854200080b00c0c0f0a840004a8000583c030303c2a007000580c0f0a840100070b00c340607854200080b00c0c4507854200080005806060a840380070b1b806060785420008
  | 9, 0, 1 => 0xb00c0c0f0a8403e0080b00c0c0f0a840100083585806060785420008000580606078a0200070b00c0c0f0a840006d80b0ac060607854200080b00cae0607854200080001c2c030303c2a10726058060607854200080005856030303c200070b00c1406078542000800058060f0a84002007000580606078407a0070005806190303c2a0072585806060785420008
  | 10, 0, 0 => 0x5806060785420007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x3fffffffffffffffffff80000000001fffe00ffff000ffc00000000000fc00f87f807f87e1e00000007ff81f803c000000000000000003ffc000001ffffffe00000000000001c001c0cc00cc0c837ffffffffff0000ff80007ff801ffffffff80000000000000000000
  | 0, 1 => 0xf01fc000003f003e1fe01fe1f87f87fe1c638e000033000033500080000000000fc00e07f806607e1bfffffff8007e07fc3ffffffffff00000003ffc0fc01fffffffe00000000001ffe000000000000000000000000000e000e07f807f8641bfffffff8007fffffc0000003fff
  | 0, 2 => 0xf0000003ffff003e000000000007ff00001fffffffff000000000000078fe0fc003f007f878786799de03f80000000000000000000000f01fc000000000001fe01fe1e077ffffffe001f81ff00000000fffc0000000fff0000007ffffff80001e0078e71c71c6733333332b2ad
  | 0, 3 => 0x1ffffc000000001ffffffffff87801e39fffc719ccfffffffcab7ff80000fff0000007ffffff80001fc07fffff81ff83c03fc03c0f0000000000000fc0000000000000780fe000001fffff0ffffff0fffc3c00f1ce38ffffe67fffe657ffbe1ff8718000e398cc0000000d52
  | 0, 4 => 0xfffffffc003ffffffffffffffff87801e39fffc7f9cffffffffcab40000000000ffffff80000007ffe1e0078e7fff1fe73f333332b2adffe00003ffc000000000000000007801e38001f801c0ff00cc0fc340000000fff03f00780000000000000000071c7e00703ffff32bf0d
  | 0, 5 => 0x3ffc00000000000000000000000000007e000ffff000f300007fffffffffffff80000000001e03f8007fffe007c3ffffffff0f001e3f83ffc0fc01ffffffffe6707801e39fffffffffffffffffffc0000000000fc00f86600660641a00000007e001f803c0000000000
  | 0, 6 => 0x3fffc00000000000000000000001f801f0ff00ff0fc3fffffffffff03f00780000000000000000000000000000000000000f01fc000003f003e0000000000007801e39fffc719cc000000000000000000fc0000000787878600001e0078e7fff1c6733333332b2ad
  | 0, 7 => 0xffffffffffc000000000000000007801e3800000000000000000003ff8701f03ffc0ff8078787986621e0078e71c71c6733333332b2ad0f003c70000000000000000000007801e39fffffffcfffffccafff400000000000000007f807f80000003fffffff80000000000003fff
  | 0, 8 => 0xf01fc000003f003e1fe01fe1f8780000000001f801f0ff00ff0fc3ffffffff000fc00f87f807f87e1e00000007e001f803fc3c3c30000ffe00000000000001ffffffffff80000000001fffe00ffff000ffc3c3ff0e30001c0318199999a9aa41e0078e00000000000000000000
  | 0, 9 => 0xffe000000fff03fe01e1e1e600007801fffc71c719ccccffccfcbf4007fffffc003f007ffffffffffffffc7f07fffffffffc3c3c33cceffffffffffffffffe00000000007ff0000000000000000000000003c3ff0e30000000198000000000400000007ff81f803c0000000000
  | 0, 10 => 0xfffffffc003fffc01fffe001ff8000f1fc000007e00f0000000f3383c00f1cfff0000007ffffff80001e0078e7fff1c6733333332b2ad001e3f83f000fc01ffffffffe677ff00001fffffffff000000000000078fe0fc003f007ffffffffffe1e0078e70001f8033c3c3023ccc
  | 0, 11 => 0xffe00003ffc0fc01e000000000000000001ffffffe0f000000000000078fe0fc003f007800000000001fc07fffff81ff83c0000000000f01fc000003f003e1fe01fe1f8787801e39c71c719ccccccccacab7ff80000000000000000000000001e0078e00000000000000000000
  | 0, 12 => 0x3fffc01fffe001ff807801e39ffffffffffffffffffffc000000000fffff8000000000001e0078e7fffffffff333332b2ad0f003c70000000000000000000000000000000000000fffffff00003c00f1cfffffffe67fffffffffa003ffffffffffffffffffffffff
  | 0, 13 => 0xffe1c07c003f003e01e001e0180ffffffffffe000000fffffff0000000000000000000000000000001e03f8007fffff87fffc03fc3f0fffffc003ffffffffffe01fe1f87f80fe00000000000000000000003ffffffffc003f007f878786799c003c7f000000000000000000000
  | 0, 14 => 0xf0000003fffffc3fe0000000000787fe1c638e38e6333333335354bc3ff0e3000ffff19ffff8007fe400000007e001f803c0000000000ffe1c07c003f03fe00000000198800ffffe000000000ffffffffffc0078fe0fff03f007ffffffff99c003c7f00000000003c003c03c0e
  | 0, 15 => 0x1e3f83ffffffc1fffffffffff00000001f8007e00f00000000000007fffffc003f007f8787fff99fffc00007fffffffffffffffc000001fffffffc000001ffffffffff87801e39fffc719ffccccfffcabfff8701ffffffffff800000006621e0078e7fffffffffffffffffff
  | 1, 0 => 0x1e3f83ffc0fc01e000000000007800001fffc719ccff00ff0c8340000000fc003f007f87800079801e0078e7fff1c6733fffffff2adffe000000fff03fe0000000000007f01fffc71c7ffcfccccccacbf40078fe00000000007fffffff99c1e000007fff1fe73c0000000000
  | 1, 1 => 0x1e3f83f000fc01fe1e1e19e677ff0e03e001f81ff00f0f0f30cc7ff80000fffffffffffff8007fe000000007ffffffffc00000000000f003c738e3ffffff9999995fff80000000000000000ffffffffffc0078000fc003f007f800780781c003c7f07ff81f803fc3c3c33cce
  | 1, 2 => 0x3ffffffffe000000000000000001fffffffffffffffffffc0000000fff0000007ffffff8001ffffffffff81f803ffffffffcce001fffffffc0fc01fffffffffff800f1fc1f81fffe0ffffff0cfffbc3ff0e3ffffffffffffffffffffffc380f81ffe07fc03c3c3cc331
  | 1, 3 => 0xfffffffffff8e3399fffffff95680000000001c719c0ffffff0cab7c07f000000fc00f87fffffffe1fffc078e7fffffffffffff32bffd0f0000038e3ffff98000000000007f01ffffffc719cfccccccfcab7c3ff0e3fff000019fffffff80041e0078e0007fff803fffc003ff0
  | 1, 4 => 0xfe03fffffc0ffc1e01fe01e07800000000000000000ffff00000000000000fc003f007f878786799c003c7f00000000003fc03fc3c0e0f003c700038e3001fffe00195000000001ffe000000fffffffffffff80000ffffc0ff87ffffff8001e1ff87180000000000000000000
  | 1, 5 => 0xf0000003f03fffffe0000000000000f1ffff8007e00ff0fff0ff3fbff80000ffffc00f8000000000001e0078e71c71c6733fffffff2adfffe3f83ffffffffffffffffe6700000001ffffffe0fffff000ffc3ff8000003ffc0ff807878000661e1ff87180000000000000000000
  | 1, 6 => 0x1e3f83ffc0ffc1fe1ffe1fe7f00001e01f8007e00ff0f0f0cc233fffffffe38ffffe67fffe657ffbfffffff8000000003ffffffffff001ffffc000000000000000000000000001f8007e00f00000000003c3ff0e3ffffffffffffffffffffe03fff07fffff87ffffffffffcf
  | 1, 7 => 0xf003c738e3ffff98000000000007801e39f8007000cf0f0f0cc2303c00f1ce3fff8ffe67e7e7de77be03fff07e07ff87ffffc3ff3fcf00000000003fffc01ffffffffff87801e38001c001c0ff00ff0c834007fffffc003f007f878786799c00000000007fffffffffc003fff
  | 1, 8 => 0x1e0003ffc0fc01ffe01fe1e077ff0000000000000000000000003ffffffffff00000000007ff8000003fffffe001f803fc3c3c33fff0f000003fff8e33980000000000780fe000001f801f0fffffffffffff80000000fffff800000000001e1ff8718000e398cccccccd4d52
  | 1, 9 => 0xfe03fffffc00001e000001e000780fe000000000000000000000000000000000ffffff80000007ffe1e0078e7fff1fff3f33ff33f2fdffe03c73ffffffffffffffff95680000001ffe07e00fffff000f3003c00f1ce38e38ce67ffffffffffffc380f81ffe07fc00000000000
  | 1, 10 => 0xffe1c0000fff03fe01e001e0180800ffffe000000000ffffffffffc3c00000e38ffffe67f806607e1bfffffff8007fffffc000000000000000000003fffc01fffffffff87fffffffffe0001ff00000000003ff80000000fc0ff8000000000001e0078e71c0000003ffff328000
  | 1, 11 => 0x3ffffffc01fffffffff800001ffe00000000000ff00f03c00078fe0ffffffffffffffffffffe03fff07e07ffffffffffff3fffffe00000003fffffe00000000007ff00000001fffe0000000000003ff80000fffffffffffffffffffe003ffff80000000000000003fff
  | 1, 12 => 0xffffc003ffffffffffffffe1fffff8ffe39fffff19fcffffffffebffc7ff1ce38fffffe7fffffd7ffe1fc07ff80001ff83c00000000f000000003ffc0ffc1e01fe01e0780000e03e0000000000f0f0f30cc7c07f000fffffffffffffffffffffffc7f07e001f803fc3c3c33cce
  | 1, 13 => 0xf1e3ff3fff8ff39fffffffff77fff00000001f801f000000000000000000003ffc0ff807878798663ffffffffffffffffffc03fc3f0fffffffffffffffffffffe001ff800000001ffffffffffffffffffffffff000000fc00f87f807f87e1ffffc7f07fffffffffffffc33ffe
  | 1, 14 => 0xfffffffff03fffc1fffffe19fff7ff00001ffffffffffffffffffc0007ffff00000000000007ff801e1e3c7fe7fc7ffff3ffffff3bfffffe00000003fffc01fffe001ff8000ffffe001fffe00fffffffffffffffffffc0fff0fffff87fe7f9fffc00007e001f803c0000000000
  | 1, 15 => 0xfffffffc003ffffe1fffffe1fffffffe00000000000000000000003fffffffffffffffffffffff8001fffffffffffe007c3ffffffff0f00000003ffc0003fe0001ffe007f80ffffe001f801f0fffffffffffc07f000ffffffff87fffffffffffffffff80000000000000000000
  | 2, 0 => 0x3fffffffffffffffff878786799dffffffffffffff803fffffffff0ffffc003fffffffffffffffff87f80fe001ffff801f0ff00ff0fc3ffff8fe000000000000000000001ffffff07fffffffffffc3ff3fcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b6db6d5eaaaaaaa0a0322224452925fffe00ffff000ffc04809104249ec90faee806e86c1f53604407ffb7fabfd55555414068889114bffd249541ffffffe00059092208493d921f5dd00dd0d83eeeeddd6b6d0000ff80007ff801ffffffffc92492542aaaaaabebf9
  | 0, 1 => 0xf21fc410927f243ebfe01fe1f87d05c818428a0000330000335000bc85b104249fc90faff806e87e1eac9fbbf8004805402aaaaabebf9a9b9334bffdbfd5ffffffffea0344400001ffe924aa055555500002c86d104249ec90faff807f86c1eeeeddd68005b6d57c0000003fff
  | 0, 2 => 0xfa900003ffff6d7eaaaaaaa0a037ff81101fffffffff5555550501884f8fe0fc027f02ff878786799de43f882124fe487d7fc03fc3f0ff21fc410927f243ebfe01fe1f87ab23665a0012015000000000afe6a6e4cd2fff4b65557ffffff80003e04f8e71c71c6733333332b2ad
  | 0, 3 => 0xfddfc000000001555555f5fccfc5bebdfffd75becfffffffcab7ffe4cd2fffdb6fd57ffffff80001bc077dedb01b782803fc03c0f0444488a524bfffc01fffe001ff87b2fe65adb7fffff5ffffff0fffd7d1bf3debaffffe67fffe657ffac0e90508000a2904c0000000d52
  | 0, 4 => 0x7776eeb4002db6abe0000001fffdfddbfbdfffdffbfffffffffdabe222445292424902ad555557a80d7f64fce7fff7fefff777776b6affff02203fff6dbf54aaaaaa00002fa37e7b451fdb5ccffaaccafff6a6e4cd2fff6ff57ffffffffa80cb40da8a75d7edaf13ffff32bf0d
  | 0, 5 => 0x8889114bffd249541ffffffe00022224452925fffe00ffff000ffc0003f77f6db6db57affffffffffff53faab7fffedafd7ffffffff0fa9bf3fcbffdbfd5fffffffffe670f813e39df7df7bfdddddddadabc4809104249ec90faee806e86c1e42604407e013f817d4141401406
  | 0, 6 => 0x444488a524bfffc01fffe001ff84905a208493d921f5ff00ff0d83ffffffffffffffffffffffffffff536044049201200280000000000f21fc410927f243ebfe01fe1f87cfc5bebdfffd75becfffffffcab62224452fe40120007d7d7d780013f16faf7fff5d6fb3fffffff2ad
  | 0, 7 => 0xfffffffffff6dbf55fffffff5fcdfd93f3924904910a888888a8aa77b0701f03fd80fd0078787986637f64fce79e71e673b333332b2ad5f46fcf6082492a1155551155fcfffb7f7bfffffffffffffddafffea6e4cd2b6d6ed07fffd57ffa80d110d996fffa492a815555542bf9
  | 0, 8 => 0xfbbfe612db7fb43fffe01fe1f87a9036208493f921f5ff00dd0fc3ffffffffb6dfedaffffd57fffffe42706607e013f817fc3c3c31406fff02202492492a14000000000076fa5553b6dfffe0affff000ffc10136063000100200111111292a13f16faf4924104422aaaaabe2a9
  | 0, 9 => 0xdec100480ff603f401e1e1e60000f813effc71c719cccceeccfcbf484ffffffc027f02ffd7d7d7fffffffc7f07fffffffffd7d7d73cceffffffffffffffffffffffffffffff8110124924950a0000000000080c00800000000098000000000442604407edb7fabfd5555541406
  | 0, 10 => 0xffffffff6dbfffe15ffff55fffc909b17400004da05f0000000f33b7f3ff7ffffdb6fd47ffffffd7f33f04f8e7fff5d6fb3777776b2ad213f3fcbf009fc0bff5f5f5fe677ffc99a5ffffffffffffffff501884f8fe0fc027f02ff878786799cbe8df9ef505bfd533ebeb22bffd
  | 0, 11 => 0xfff02203ffffffffeaaaaaa0a0376f81101ffffffeff5555550501884f8fe0fc027f02ff878786799c1bc077dedb01b782803fc03c0f0fa9fd55adb7f243ebff55ffff87cfc5bebde79c719cceeeeeefcab7ffd2aa9924924a85555500057e1bf9ffbfc924925422aaaaabebf9
  | 0, 12 => 0xcccd99ef6dbfffc01ffff55fff82fa37e7bdf7fffffdffffddaffffd9400006dbfffffaaaaaaa8280c3e04f8e77df7deff7777776b6af9f827c724920822111111115154800488a4000000000aaaaaaf00037f3ff7fffffffff67fffffffffa001fbbfb6db6dabd7ffffffffff
  | 0, 13 => 0xdec1c07c0b7602b401e141e6198fffffffffffb6dfaafffffffafe6222445292400000055555578001f77fcc27fffffaffffd57fc3f0fffffe613ffffffffffeabfe1f87fd4feaad249200100aaaaaafac27ffffffffe4b7faaffd7d7d7ffff537e7f9492012002aaaaaabe8c8
  | 0, 14 => 0xfbb02203fffffd7feaaaaaa0a03303a414218638e6331111110354991d22a9492ffff09ffff8007fe553604407f213f817d41414014065640c034002402a0000000001988003665a0000000000000000afe484f8fe0fdb6ff57ffafafae799c427c7f05a0136817fc283c33cce
  | 0, 15 => 0xedffbfefffffffdffffffffffff54dc99a5fc84fe05ffafafaf501884fdff6fc027f02ff8787d7f99ffff26697fffffffffffffffd406888fddffffd249541fffffff5fc8f813e39cf3c719fdccccddacabfffc388dfffffffffaaaaaa82e6f3f16faf7fff7deff7fffffff6af
  | 1, 0 => 0xa9bf3fcbffdbfd5fffffffffe674fc5b209fffd75becff55ff0c83484d0aa0fc027f02ff878280798c3e04f8e77df5d6fb3777776b2addec000000ff603f400a0a0a00000fb13f7bc71c79dceccccccacbf4003c7720000000005555557d1917f604407fff7feffd5555541406
  | 1, 1 => 0xa9bf3fcbf909fc0bff5f5f5fe672b20e03e0012015000a0a0a30cc7ffd2aa9fffffffffffffaa87fec000000036db6dabd555555414061f027c738e39e73bb9999995b57800000000000000000000000000084f8980fc027f02ff828780781d537c7f07ffb7fabffd7d7d73cce
  | 1, 2 => 0x21302203f6dbfd5feaaaaaa0a03444488a5ffedb6af5fffffff501800000006db4925502aaaaa80001fffffffffffffffffffffffffffa9bfffffffdbfd5ffffffffffffb2bf5fd3fa5fffe5ffffff0cfff981d20a16db7df77baaaaaa83aacac8180680dec07e801414140331
  | 1, 3 => 0xfffffffffffefbfddfffffffdfecb05a618db7d75be4ffffff0cab7c87f556249fc90faffd57fffe1fffedfdeffffffffffffff76bfff5f402003aebffff98aaaa880a020fd13fbde79c719ceccccccfcab6a2e44d2fff492559fffffff8005bf9ffbfedb7fffc23fffeabfff9
  | 1, 4 => 0x5602aa52480dbc1400aa00007822224452925b6de00ffff000afc084c0880fc027f02fa828280280d537e7f95b6b7683fffeabfffcce9f8b7d7b6dbaeb611ffff55f954c44488a5ffe924aa0fffffff00037b24452fffd92fd07ffffff8000c0e905080008210080000000950
  | 1, 5 => 0xf7702203f6ffffffeaaaaaa0a03109f1ff7f804fe05ff0faf0ff3fbffc0880fffffffffaaaaaa8280c3e16faf71c71c6733bbbbbbf2adffff3fcbffffffffffffffffe6776fa5553ffffffeffffff550ffdb7b0200903fd80fd007878280661417206108200000080000894000
  | 1, 6 => 0x213e3f83f489fd4bfe1ebe19e67109d1f81f804fe05ff0f0f0cd23bffffffffbeffffe77ffff77fffbfffffffc92492542aaaaaabebf9000fddfc000000001555555f5fc909c1981f804fe05ff0f0f0c501a82e40c27df6db57baaaabbaa80df77fffb7fffffafffffffffffcf
  | 1, 7 => 0x5f46fcf7aebffff99ffff995ffecfc5bebdfc947514cfafafafcab47c09f1ce3beb8df666e6e6d655be67fff27e4fff87ffffc3ff3fcf444488a524bfffc01fffe001ff84fc5bebd6dbd511ecffaafffcab484ffffffc027f02ffd7d7d7fffe8889114a497fff957fffc003ff6
  | 1, 8 => 0xa9bf2603ffdbfd5fffeabfe1e077ffc99a524924950aaaaaaaf0002eeeddd6b6d0000d500007ff8012427dff6fe013f817fc3c3c33fff9f802003fffaeb7d8aaaaaa0802790fe208493f921f5ff00ff0fc3fffc0880fffffffffaaaaaa8280cc0fb0718000a2904c8888894d52
  | 1, 9 => 0x9a0334a490000014000001e0007b2fe65a001249500aaaaaa0afe4000000000024902a8000000280c3e04f8e75d71d6f33337732b2adfffb7f7bffffffffffffffffb57d4da1541ffedfeaffffff550f3187c09f1ce38e38ce66666665655bbd8380f81fec07e803c3c3cc331
  | 1, 10 => 0xdec1c0100ff603f401e0a1e0180c447eeff248000000aaaaaafafe57d1b904ebaffffe67faae607e1aeeeddd68005b6d57c0000003fff444d99ed24bfffc01ffff55fff85dddbbad6da0001ff0000fff003d5900000000900a8000000000000be8df9ef5d6db7e23ffff32abf9
  | 1, 11 => 0xcccd99efffffffd41fffffffff800000cf600000000000aa00f03c084f8fe0fdb6ff57ffafafae799deeffff6fedfffffffffffff3fff77702200002db6abe0000000a037ff81101b6dffff0a55550005003ffc0880fffffffffaaaaaa8280c000d99680000000000000002bf9
  | 1, 12 => 0xffffeeb7ffffffffffffffe1fffffcffebdfffff7bfdffffffffebffd7ff3defbfffffeffffffd7ffe0ac0554800012502800000000f00000000124804940000aa0000000000e03e0000000000a0a0a30cc7c87f1046dbfdb5faffaaff87e1ffffc7f07f25bfd57fc3c3c33cce
  | 1, 13 => 0xbfbf7ffbfffbff7ffffffffff77fff811016dbfdb5ff55005505018000000001b48055002828280001ffffffffffffffffffffffffffffffffffffffffffffffffffffffa2224452db7fffef5ffff550ffdbffff984b6dfedaffff807f87e1ffffd7f4ffffffffffffffd73ffe
  | 1, 14 => 0xfffffffffdbfffebffffff5fffffffeddf7ffffffffffffffffffd8002d55600000000000005578012fefdffeffd7ffff7ffffff3bffffff4aaa76dbfffe15fffe001ff82227eefe925fffe00ffffaafffe7ffffffffedfffafffffd7ffffffffe04407f25bfd57d4141401406
  | 1, 15 => 0xffffffffffffffffffffffffffffffff30924924950aaa00aa0ac27ffffffffffffffffffffffffffffffffffffffffffffffffffffff000000009240001ea0000aa0003790feefe493f921f5ffaaffffffffb7f77fffffffffaffffffffffeeeeddd680049254280000002bf9
  | 2, 0 => 0x3fffffffffffffffffffffffffffffffffffffffffeabfffffffff9fffff75bfffffffffffffffff87fd4fe209ffffb6bf5ff55ff0fc3ffff8fe0924924a8550505065191ffffff27fffffffffffd7ff3fcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 262 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 262 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 262 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 262 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 10
  | 6 => 114
  | 7 => 744
  | 8 => 649
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe842fe77d8b869adcb95d45ab69fa7267f6dd09d708630675314ee6a49fb847b15c6dd8b02268900
  | 6, 0 => 0x964927b39396f6068b214ef189c0b7f589a79a2288506fb28566309c8423a45f809132ba8007aaaf7a90706e793cfea778f6d2f978b2f64f77ae1b0c755c976c74becc95749879cc6f06d3a76e94b11d6c8e5b796a420f9569732c7968a355bc5c8fd48a5a8baab05a312000504ae19a4df097a04b1e5a34483f270246f2ed0e46519f9c4629b061438c751a43607b694332d9e642c53d8640a0009b406e920c3f2c05cf3dde80933b99942a3a7c1123325785ae308c04822f40d9a02e2f3ae42896d673226362d5214b1abc1b61d29716ab25691697420c15bbfb5b1368139b0cdc2b190c8b4dae0c28f2e30be9ac560a56ac7408d99a5b0190db87015a010c
  | 6, 1 => 0xff549a67fe771635fc6308c7fc1730e0f9ff1d63f98db2ebf90ed13ef8876c37f7796ba3f35b4d31f346236ff29bf9e2f02f00fcef2e535aed0f12d8ec85d586eb9465f2eafbe1ece564a16cdf6a06c3dcf51a56d9027616d69a1b69d3904613cd248c79c9451e75c4ebf93dc4d75a04be8d8a35bdd9af72bbe4ec60ba473dcdb9c316e4b990185cb6ff6b68affe440eae12a2c2ac75b2bfa4ffca84a4471561a3e1cbc6a18781cc9fc463059d5a87f59cd4e14b9ae91edd9a89d73a9a5df8d697fd7bc6965cdd63
  | 7, 0 => 0x11ef46d711ea18a711a83f7a119491301164664f1145afce11279cb4111f02281101aadf105fae6e102d92941012983e0f9bb3750f950e8e0f6354fd0e7682f00e0131d90dac57240da73adf0d9fcfca0c51f0e90c18f2de0c09eee00bcbc8620aec1de60998f671097a410809717e6808ff05a508ec05ad08c81e480898c72f0891d3ec0821da9d08188a68080ed28007a62c03079c6dbe07778738076ca8b507689f95067b72fa06702c4b05f4b6be05bb124b053fd1390538722e0531292b052b320004c274a204bc7839046c56c7044488220439375003b6601302d6b59702af43b602a5da0702225ac901d9bbc600e3454100957acb005a07ef002483ea
  | 7, 1 => 0x25f32dae25c807b925be996724d1ae5b24a7126b2490f63623dc85f7236cd5f9231042d722ee679722a62f72227764612246f04721811b9d208cfc252086e9f0205b4efb2014f6c61f545e271ed10b7d1e502afe1d79596f1cbc460c1caf01861cadccc41c3db6211c1b4f211bf5e1041bc4a2331b2a1a5a1abab8251aad2f181a8ed1bd19fed26a19edad7f19b0ffe619564e121931313f190d62d619011df91874ded0181c0ca31815c0da180efdfb175808f01735268416ab2569166030cc163e723d162a77ff152e337514a27132149189b61467593813cdcef51381e6ae137d159a13525e141300b68012e3be4f1297dbf81248e20b12373fbc120d0f3e
  | 7, 2 => 0x3e7a741d3d6d90453bb7bdcc3b8dcaae3a0ea200399a680e398eef70398a6ff0395d73d2393e297538fe7c86386bca8c3845b196379404a136e9b4de3652973f35d2ac5935a094a8356bab40351f4d253513e2cb33a2557d3315346132efd1de32607e9c30e893b330cdc6a930c1874830be6335301b0d462ff0b5442f3b37e52ee83a8a2ee6c7182e8bd2fe2e51cea52e2d98992e17c79a2dc2b55f2d7716ed2d72c6fd2d62ead42d3c4e342cd9ad822cb24ee02c5b9b5e2c0bc31d2be83dee2b4fb9e82b03cfe62ae9074229d01c172931c02928a985ec288d79c928727a44283e12892822d25f27c49a3a27658a05274327e32686edaf265d765726332fcf
  | 7, 3 => 0x57105f8757070c4f56e1b73756b5173b56b3e7e056996fef56650c9955e5f96d55d15a345547e0d55525312454ab2a7e548765b6545d04a75442c475536a91e252ffcd5b522f72ed51f84f4f51bceae651b91b83511fbe8b50ffbcde506bb8a34ff47d504f58c62f4eddeff44ec417a04e898dde4e6927524e50438c4e04f6154d9065bf4d8ff10f4d3320ad4cdeec904cafc42b4c940c4e4c87408b4c350c634b4b224f4ad4bf8d4abd171449dd75b7495d7fa1492d72574763d51245e4475e459003fa44a83e89447ee74c446036eb444248e843c02be142d148494238d4a841add9084128b8584126724d3ffaff393f9cedd33f61959f3f0ca2f23ed82e5f
  | 7, 4 => 0x6889e073683c854e6825a1bc67f50e0767cc068867887f666770f194675e6a2867506bad673ef01566fe057966dbb4016676544665392d3d6507beae64e4a61b63f6989a63e0daa362fb681962fa3f2962d1bbfe62ccf2c4628166f961cd611161b2090b619ef2b8603cf8c25fc99ec35fc198275f9283995f7e12cc5f739b2f5f57bf115f4173ee5f2610855f153dc55ef28c9d5ece81bf5ecd45525e8bc3305e5ce0595e253fc65e0501665ddd122b5da8f1285d448e255d2738d75cd063465c19f3645c13b8715bdbbd6c5bc1c96e5b4549cd5b3480da5ae63bb05a7198165a3f1ea55a25d20559fde2ca59b96e775821f3d657cb9c5a57b36da45760a783
  | 7, 5 => 0x8386b1e28341444a831915828159c9f081039ef480c26a088090e31c806297bd7f16c98d7e5e499c7e36f1407e1641fe7e0913087ded75287d7fd5b67d475ee27d3b79e17d2cd0197d0a8db37cf9946c7cea88a37ccf0fb37caee35a7c8e66227c5e952b7bf5e21c7b4e07a07b2246947b040a537acfe91f79fe75a079b95a237925a6a678af36c17897571877805b8c77210dc9770b5dba7664c19b761865427567283f73a2ad457318b35072562a0c72226be5718e1014710571fe70dfdc7e70abd6ca704013f5703e3a6a7020e91c6fc629b76fb786d66e295eb96de78ef06dae2cad6b7f01cc6aeacc3e6ac2dd036a96cf486a929aa269fc764668d49d9f
  | 7, 6 => 0x9cc33aea9beccdd89b0e5f319afabf3e9a5e12cf9a3e723999d39a8b998be164993a630598c5d5839832d57097fd7bc697bb0c7997acbdb196cdc567967786b6945064bf93dbdd189393c6f5937bc7e49254013c91e15be491cd47c6919a97cf91755c6c9113a2ba90faa97290c20f4b9097c24a909189209004c8ca8fb24bf88edb3c378e51afca8e0c591b8d6c3d408d0962348b7232308b4205528b02c9b08b00c48f8a6c67b38a1a74a589a8159289943981897430fa881bae0987c8eeca874670d28739ef8786edd94586a57798868ac88b867d885d864f6fe9864a1761857a9b8084948c63848f9194846045eb8422344c8403a9ca83e04d168395fa12
  | 7, 7 => 0xb57b861fb537b285b50de9bfb398956eb374fb76b34acaf8b324b0d3b2df2d80b2b73e45b265586eb2451aecb20c4066b16d63a3b10fec96aff90b2bafcbf7edafba7b93af52cb6aaedc33f9ae5f719fae59e497ae2abbd7adadf1bbad2eddccacf5c393acc4bd5cac5f7615ab4a57d0aaaf3a22aa95e791aa85986baa1d5a1ca9ff5d3ea9c70475a9430d46a92d13a9a84df81ca84c7657a7e08a16a7df69cca76d6ab2a76b286fa7243d11a6b6a45ca6899dc3a668c145a5efcd55a5b7b460a5763f59a52edc54a4b936b7a4a0d751a41daf15a2d4b0bba17419bfa0b572eaa02c1f6a9f6208409ef5815a9ef1b5419ee8402f9dbfc3e49d693aad9d199266
  | 7, 8 => 0xc87af868c839d281c7b1a5d8c770eb89c620ae6ec61e73d1c5ba0898c57678aac4a1cf13c45d8fa7c3f6374ac3781d1dc30144a4c244f79fc219e298c1f3b497c1ef4465c1e6d52bc18604b2c1609695c11c134cc10ff2eac0f303c6c0e62d03c05b82abc047c27ec03691f8bfe9d392bef72578be8be309be4a9776bda6d551bd8f8998bd816734bd67066dbd343ab3bd339cbebb45ae94bb424277bb1f6992bae25455bace1b3bba28122bba1050b3b9f80808b9647dd8b95c4acbb9344ae2b89f86c5b89a4bd5b83022a8b7a1f54db78e6097b7789a57b777c4cfb7599c14b745e89db739b4d9b71603e4b6f26fbbb6c626e1b69bac16b6925245b5d52153
  | 7, 9 => 0xdc8abbcedc185a64dbef145fdbbbd8b2db8b9fa6db57c61adb126aabdafe5c63dae8fa02dabf9265d9ec8cf9d9e22a7dd9c529f5d90dbaecd8c02ba6d8ab8c6dd8726130d83d9c09d7c9d0fdd7b762f6d74b9fccd72631afd723b091d69cffafd67945fdd654ba97d633f60ad5fe0f03d49770b0d486754ad46a395dd42cda16d3eace02d3bf3db6d3baf971d39c51fed323cbd4d2abcf64d227c0c0d17678aed168923cd146d3add0298d22d02833bad008803ecfcce651cfb91ec9cf121335cf1008b0ce85770ace6bcf8ace46616dce143b7dce066fd2cd679067cd5ae5fbcd3d5fe9cb9fec7acb9de560cb82671bcb761153cb7526edc9e741a6c8a7baef
  | 7, 10 => 0xf10f8f43f0f52b22f0efa983eefdf988eeedbd98eed6a05ceece64ceee9f484bee667abeee5ea42fee0f2c2aedde4b17edc161b4ecdf4bdaecd6a87fecc76811ebadf43beb5b6847eab87239ea7e5a58ea267ae4ea010cc7e98525dfe97086a6e95de944e8b96856e88adf22e873e297e73c13c8e6e25abfe668c321e5fb1fdbe56d3d5be485ba91e3d9d697e2d72b5fe2bad37ce1e899f6e18f4f1fe17f25fde0f8803fe0d06929e07e1902e02ea024e01c9ac7e0183b01dfc005fcdf358e02df2f56a6defe42a2dede61eade98d7abde6f41cade5c4386de495e59de1622acddd3ba28ddbba01fdda7b50cdd777b33dd1950dedcf51a56dc9f5b07dc9a3549
  | 7, 11 => 0xffdf9f6affb09ff9ff68985bff3faf68fedbb7f7fed01455fdacc1effd9c6aa0fd9ba2b8fcef2995fc38c45cfc09642efb44f4a7fb3c0fc5faf72a31faa06856fa0e9511f9f70493f93ef3d4f8d54773f8876c37f85763bff82972b5f7ea53a7f7aedcd5f766e720f75ce064f6be1b59f6650233f64e45d9f5ef30d3f59009adf4d3bca8f494a606f48dc47df3340a00f2a5904bf264f621f25056e8f21768ec
  | 8, 0 => 0x165c071915ecdf7b15c9f8f41526407d143b447a13d5d6711398ef5013741cbf136fccfe13172ba7127e084312621fea121250461207000811f56dd811aa665d10fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e5a47ce0e0815b50d0d0f390c773f860c0d30c80bfe0a830ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6098434f4089092cb0833f08107db97c807a8ecb8074f5184072b442106f8520306e1b524069910f8068a022605dedabf053879fc04d92638048b09aa0455b2390449746d03976f4402b2e7c0029f3d0302364b0c02211b0c01dbcf08018e46f8011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2e5e87332e5ad0f42e33970b2dc2dfc42d8fa4172d85324f2c3f58a52b7606152b6edaf12adb030f2a7f57d22a709c152a4383fa29c14690299e18fb298a64c92946da27292cd5a028f77bf628e43b1e28c93b4a28c7ba9327b71d742788a41f2770017727335ae82629e4ba254a64ef24ebbc0224b74147247c3e7f2406283b23d8dc0a2374e4992337f35b22cbe4a522a83ace224ab559216a7a5e209f677720413c611f6c42e51f598dcd1f521a9e1f233dd11e9031351dedaf2f1d6cc1251d48f2521c726da01c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51a19358c19cec221191da05118f6971718d249fc1884162217beeb921795e897168f19c1
  | 8, 2 => 0x4b8bd0864b1a6c944a65ae6f4982a83a48f213334881287348729a8747fa03ff47aa86504732c7a14719203d462a81b7460f732745c4a49d455186bb44bce07c44542e9c4424224d41bedf3841a5e61041579f7d4127055140fbaa51404f1c0b404bf1993f465bba3f3c68383ef803273ebff62d3e95daab3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163bef7fd43b6203c23b44520b3accaced3ac240543a909cad3a5d6d8d39def1f937839df3375cae6736703f8936650291360b263135758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f330faf92326090e2322fe9df321af598315793512efb36e42ee48080
  | 8, 3 => 0x640b0b2163e0daa3632cf89862e4a824623d59bb61ef8f45615cecf9611f4c9560e283725f0070025ed814615ec4e5225df314645d9313835d16d8ca5ccd19515c99a7b05c2d31435b642e405b4549cd5b03cc9f5abc8ed05ab1743c5a9e160e5a659f515a126cd75a04d7e259ad0f6d5985c2375843cc1457b36da45709eed657071c3856fefd6556f6dacc56cab36255b0691a5566f34b5531749d54faa4b654b439e854acda40547a381d53f686ff53af9a6d536d36bc52d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb50a4bc874f47666b4f3dc68f4f23b3f54eca5aec4ddd2f934d654bd94d1f0d0a4c976bcf4c3413564c197ce34beff093
  | 8, 4 => 0x7b0410d47a7d515179fcbc3979eed83c79eac4a4796de2c779026b76789c2ad678684b4e775fe21d7703944876f5200b769239d87656ba3b765248257610422375a3384475799391744b2fc67433b9e77432ac4a74202eff73f2d57473f1f2d173c806ee737eae2a730253f4723112c2722f1a6071e3484c712eded371246430709f29e0709007b36ff842d26fe334a96f7703606ecdba586e9f6f316def1a866dc9ac696ce1db266ccba2d86c7230226c3fb0cc6c2af9786be59fe46bd100ab6ba28d8669a020e9698745fb689a8b93687be4eb686b79bd67c38335670c27f966a00faf668492776673a3f365bf9eef65a9e554658d4dec6589e6d0650d0185
  | 8, 5 => 0x8f50254b8f2bc7448ebcff4e8e8a72468dbb17a38d8d8c8c8d7050208d6ad0bf8d6196138cf9d90f8cf5db518cac0e998c564a1f8bd5dd3d8b313f378b0f80e88af104c38abc432d8a80765f8a59084f8a4c211089e55ab8891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e878f7c00866a8faf862c0e7885a5fba6847d64f584515c6283a7510f8324efd282f60cfb82bdd06b81825f16817a4a4981609163814eb243813494a080f8674380bf2f298059a252800163fe7fd0a08c7f3218677eb1fcf27e6dab6a7e66cd0b7e29b6107e22d36f7e1902957ddf8e827d8efbe07d7af2fe7cd1c3137c35fc257bf5a68f7be224367b71e4607b34b1e6
  | 8, 6 => 0xaa8f5ebaaa0ea173a9dcb0daa9873909a9167427a87d0737a854886da8249728a7da70eca7b45779a7a52599a787170ba7325707a6ccf1cda69ea38aa5e1048ba570bcdca3bc95ada2bcd0bba1f93924a1798e489fe86e8d9f9d36f59f7083209f665d639eb0b8559e6b37349e57715f9e5286c59dbed3489d99e6009d7dd3be9d1eedb49cc2dcc39c2db8489b2729919af4a6149a6fb1559a24df7599e605dd98a02c33980b9786971576b396f806e596c7ac3d96bfd52d95dafd7595a5e40294ba15be93ed392e92eddded92e0a5cc92b76c1d9292db569247594f92251e76920cf37f9176e311916cbbed90ca03d590bff9e990bdf752904481bd8fac9e2b
  | 8, 7 => 0xc35c2706c31a71ffc30c1d85c25b793ec24ca125c1c961a3c1a17268c1905420c188a4c0c0b1d38bbf604b5fbeaa9bedbe46a967bda79e73bd29a123bccc0212bc96a868bc61b383bc493651bbe65413bb73ec4ebb314856baf6b536bac7e909ba6412eaba5dd02cba193071ba1050b3ba0fad65ba0d321fb9797ea2b95c4acbb94a71c2b917cd8fb91526ddb8fca74cb8e99161b7304f88b6b87180b5f3d32ab5c96880b36f1e86b359fd8cb3294770b12b8a76b0ba412eb0a24d24afe6373aafb0dd90af18598aaec60e88ae42d19aae0204a9adb40031ada8e087ac905a35ac36fad4ac0707d9ac03c689abd1ae2fab8d39dcab8343f3ab31a285aae6729e
  | 8, 8 => 0xe1b418c1e052c65fe02ff8c6dff6d8e6dfdc66f4df632782df3590d5dde4342cdd4e61d9dcdb46dbdcae7700dc11c6f9db22e5a3db194a79da3e4308da3bba91d9ce1a0cd8bf007fd8a058a1d886ad6cd85153c2d702bf77d6069045d5a17579d56e1b5dd4a43cbbd4950c5cd4029aa7d2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d220727dd170931fd0a58c92d0a04b2ccf2bfc21cf0f4546cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb22ca65cb0bf4d2caada87dca247a61ca0f6bfbc88e04d1c7b2b977c78ef939c74fc98cc749d4ecc6961c3bc665ab70c5abd254c57678aac4fea445c4724e40c401c7bcc3c94e1ec397ce49c3951c46
  | 8, 9 => 0xfbfa4a8afb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa15893bf98187cef9305a69f7e6f7f4f7e43a7df7cc7253f6ba45b7f6b1a46cf65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2cdd8a2f29f9c74f29d48ebf16dda4df110d2ecf0fa02bdf0ec9208f0cb414af0ca0198f0c94cbff02010b5efa70086ef56e089edc89cd9ed4cb68ced407379ed235708ecd2ff23ec49cb77ec02065ceb6e52dfe9ece1f0e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7919837e6dd75bfe646e807e5ca1755e5b9d19ce5b3348ae567925ae4f1973be4c3df4fe48b24f7e39c45fae2b31bb3e2699555e25122e0e1daa23b
  | 8, 10 => 0xff4ee851fea82cddfe9888c1fe2600bafe02d276fdcbb131fdae81a5fcd07d12fc481500
  | 9, 0 => 0xfbb07c3ff98822dedac79d07d292fa8ecd087d4bcbc2a3a1be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6000000010c1040011c3040e30000000460c520500195460c13000011c30406300000d943100300000000000a101001cc4550030000000631152040011c3040a3000000000100101001c5460c130000000215002000011c30455300001d94310030000000000000010000005885200000d9155003000000030485200000000001210100000000c0101000000010410200115460c1300001d54305530000016460c13000011c30485300001c4460c13008550c15500400870d915500400000c5460c13000000035081201
  | 1 => 0x63115200000004000e200000000000000000000600552000000000006104000000000a105000004140a20000000000c1104000000180e20000000214022000010c15500300000006101620000105460c1300000000000210100185460c13000011c304d53000011c3049530000041460c13000000021455200000000000610100015460c1300001d5460c1300000002141220000000000811010001e460c1300001d54310030000000304c5200001d83045530000000000c4103000000000e101000002140e2000000000000007
  | 2 => 0x580e20000000038122000000031455200000000001410500000164d42000000005812200000003040a200000003050520000000068552000000000000005000000000a1040000001812200000000000000300000000c110500000355002000000000081104000000000e10400000354d42000000036500200000006050c200000000000e105000003041220000000000c510500000460c120000000064d4200000000000000400000611152000000000104105000000580a2000000000006105000000000e1000000000000002
  | 3 => 0x1540a2000000046055200000000591520000000354062000000015402200000002540e2000000030515200000001040e2000000041500200000004350c20000000254062000000000012104000000001210500000068c12000000030416200000000641220000000400122000000000016104000004540a2000000000016105000004540220000000165142000000005412200000004000a2000000005905200000000000a100000006011520000000264d42000000005802200000006211520000000455142000000000016100
  | 4 => 0x58c1200000003040e200000000281220000000654c120000000304062000000015500200000000600e2000000036504205000004140e20000000464d4200000003140a20000000000851000000035412200000000080e20000000620d5200000003140220000000008062000000016412200000000585520000000001151040000025412200000000280e2000000010412200000006010520000000455002000000030455200000000180a20000000460022000000043055200000000080a2000000005900200000003540e200
  | 5 => 0x304d5200000000008510400000058952000000005841200000003540a20000000304952000000030441200000003540220000000314122000000020485204000001040a2000000025402200000006550c2000000005815200000003140e20000000154122000000030415200000000540a2000000045412200000001540e200000006141620000000000d4100000003150020000000400062000000041412200000004540e20000000008122000000045406200000006500e20000000058c520000000431002000000005806200
  | 6 => 0x10d100000000004110000000000c510000000000811000000000109100000000010510000000000c91000000000002100000000001510000000001151000000000095100000000011410000000001001000000000012100000000005510000000000d5100000000010110000000000c11000000000006100000000010c10000000414022000000025500200000000540e20000000614c120000000058d520000000054062000000065412200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5040003000200010000
  | 6, 0 => 0x61d0009011c1b1a1918170016151413120f1109100f0e0d0c090b0a09080706
  | 6, 1 => 0x1c1d1d2b2a091a1917060f290020281c1f2726252415230b2221200909111f1e
  | 6, 2 => 0xf32101527310930001d16192f172e272d230517000f232327230f2c23231023
  | 6, 3 => 0x909093627350b340923271c282300001533
  | 7, 0 => 0x4b4a490a4847464544434241400a3f203e2c3d203c2c3b3a39380b20320f3237
  | 7, 1 => 0x5d48285c565b40285a4059090f5840485756554f545253385251504f4e1e4d4c
  | 7, 2 => 0x1f0b4448680f433a676640406549485464536362383d0f406160535f560f4f5e
  | 7, 3 => 0x71703e381f5e6f6e403b554f533d6d56216c0f0f0f533b4e6b0f5e186a1c6909
  | 7, 4 => 0x531e3d3d7a3c3d09790a460a4670786877384009764f09753d74203d73720b09
  | 7, 5 => 0xf7352801f3d0f404b567f6e7e1e3d7d7c0f1e7b1c3a53444674096c5e480f46
  | 7, 6 => 0x4c20618b4f47500f8a66894088874086858483824046563d81741c405b612940
  | 7, 7 => 0x919048401f424e225e4059401f468f400f2c372048468e4664480f8d8c1c3240
  | 7, 8 => 0x185348287b1853000009438a98973d163d53236e469695949363925385874132
  | 7, 9 => 0x3d4f280b254f464940521e46239c9b4b533d40537f3d3b1f0f9a7253998c7046
  | 7, 10 => 0x1ca58d3b50535e4fa45f1840a30f0b68a2a16c1e288676a01c409f9e381c9d0f
  | 7, 11 => 0xa900445553a8535346840f82228e22204f501e56532d609d23a755a61e0a5648
  | 7, 12 => 0x59405340aa9a3d0f403d4d3d404a40384c4074813f3e4147565b533d3d0f0a73
  | 7, 13 => 0x87741f534853ad0f8f0f4848433d530f4863ac405a465260406e22ab4820400f
  | 7, 14 => 0x9b204653404640764092405648405656006f999f488aae3d964092533d563d85
  | 7, 15 => 0xb1a14ba5503d3da03753b08c488e09509e3a5556af3a709974183d8a50680f42
  | 7, 16 => 0x4032ac3d0f0f0f53496c3d46b309991e3d5f9e5556489d3d56b274535c0f5318
  | 7, 17 => 0x534852235374a8606e4a3d40404046533a369d2c465f484081423d4040405ba5
  | 7, 18 => 0x3e730040b60c20b55464533b1420b44d0f614a2855486e0f5a20233f223e5087
  | 7, 19 => 0x8ab04f530e563d0f428c6c960b4032920f383d4e5a0b5e4487203b53532240b7
  | 7, 20 => 0x3d736e0f56537240bb70ba746e6f224040481e4099b9385348536e40b8482c1e
  | 7, 21 => 0x403d3d0fa148405612c01fbf0f0f8244493d46be6f0a289ebd1f4000bc3d401e
  | 7, 22 => 0x593dc5c4209d56740f4892530f73c340373fa5c248c1204040746c1e700b5f53
  | 7, 23 => 0x6084824809c62040
  | 8, 0 => 0x60419473be46460f0f3d60cc5641660f3d46c84046c9cbca464641c974c8c72c
  | 8, 1 => 0xf0b20462240d16ec9c8d053cfce466656ca463d410fce0f28604674cd464041
  | 8, 2 => 0xc94046d40fd3d15594cd66ce56c90f56ce5060aad30fc90f4040d2410f184653
  | 8, 3 => 0x660f53465646c9d456cbd3cdd241403d0fcdcd56400a464660d266cd3d5638c8
  | 8, 4 => 0x6646d556ca60d7c953d7410fc7cd3d226e0b3d3d60cd0f60cbc953524156d6d5
  | 8, 5 => 0xc85040c85053cdcecb463b56ccd80f3d5360404640460f414640403d460f0f46
  | 8, 6 => 0xd3ce5640aa400f42c95666404156563b56400f4146554194ce3d565518d0d9cc
  | 8, 7 => 0x463dd36e425656413dcd53da1f3d0f56c746c8464018563856564649464f41cf
  | 8, 8 => 0x4656cd0f40cd6ccd0f56204041d20f41404b0fd53d0fd46653c83d4956d3566e
  | 8, 9 => 0xc8465641d6228c6e4056d5744653c92cd03b46c80fdad6c90f4049323d0f4040
  | 8, 10 => 0x3d3d502828464244cb53564f41d73dcd6046464256d9563d38466046206c404f
  | 8, 11 => 0x4049445046d31f463d4240563d0b5653cdd840564046d80f41946c60d1ce56cc
  | 8, 12 => 0x66cc466c2c560f74cd6c32460f5650464646944655564956ce1e660fcfd360ce
  | 8, 13 => 0x40384f3d406e60d3284fcd0f60536cd24040d13bd4d946cd0f0a0f0fc9496e22
  | 8, 14 => 0x32da560fc90f56c8524b56530f0b0f66663d3d46443ad6c838d366d356564644
  | 8, 15 => 0xc9d9524040604140464b463dc8ca2cc9c9560fc856c73a560fd3cc46d7ce4446
  | 8, 16 => 0x7340180f6646d060d33d0fd3c9cf60402874460f53403d74606046d8410f730a
  | 8, 17 => 0x56cd564b56735240464b3bc95553c83a3d5356ceceaac94674ce1f600f0b4046
  | 8, 18 => 0xcd3822524f4641c9cd414bd540569466d13bcec80a663acc60383a56cd4f52d3
  | 8, 19 => 0xf73604046465056cd0fce5666560f1846413d6646d3dac946d03dd8460f46d3
  | 8, 20 => 0x46730f46aa4655d932
  | 9, 0 => 0x46463d3d463d3d3d0f463d3d3d3d3d0f3d3d3d3d0f463d564656560f3d3d5656
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 6 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 7 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 101 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 101 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 495 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 495 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 372 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 372 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282365415603373939907214483264634880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105119__k11_aux

theorem PEqualNP.Outside.V_meta_105119__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373939907214483264634880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603373939907214483264634880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105119__k11_aux.upper, PEqualNP.Outside.V_meta_105119__k11_aux.lower⟩
