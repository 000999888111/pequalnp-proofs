import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129373__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd88dd
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x33ff33ff00ff00ff33ff33ff00ff00ff33ff33ff00ff00ff33ff33ff00ff00ff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xff55ff5500550055ff55ff5500550055ff55ff5500550055ff55ff5500550055
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffffff00ff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0550055f0550055f0550055f0550055f0550055f0550055f0550055f0550055
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbbddbbdd88dd88ddbbddbbdd88dd88ddbbddbbdd88dd88ddbbddbbdd88dd88dd
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf3fff3ff00ff00fff3fff3ff00ff00fff3fff3ff00ff00fff3fff3ff00ff00ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55ff55005500550055ff55005500550055ff55005500550055ff5500550055
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff33ff00ff00ff00ff33ff00ff00ff00ff33ff00ff00ff00ff33ff00ff00ff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0fffffff0ff00fff0fffffff0ff00fff0fffffff0ff00fff0fffffff0ff00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf8dd88ddf8dd88ddf8dd88ddf8dd88ddf8dd88ddf8dd88ddf8dd88ddf8dd88dd
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfbddfbdd88dd88ddfbddfbdd88dd88ddfbddfbdd88dd88ddfbddfbdd88dd88dd
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x88ddbbdd88dd88dd88ddbbdd88dd88dd88ddbbdd88dd88dd88ddbbdd88dd88dd
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf055ff55f0550055f055ff55f0550055f055ff55f0550055f055ff55f0550055
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0fff3fff0ff00fff0fff3fff0ff00fff0fff3fff0ff00fff0fff3fff0ff00ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf8ddfbddf8dd88ddf8ddfbddf8dd88ddf8ddfbddf8dd88ddf8ddfbddf8dd88dd
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (9, 11), (10, 11)]
def r1sG : List Nat := [1, 8, 1, 10, 9, 10]
def r2sG : List Nat := [0, 0, 3, 2, 11, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (8, 40), (42, 34), (42, 40)]
def r1sG : List Nat := [8, 10, 8, 42, 42]
def r2sG : List Nat := [0, 2, 40, 34, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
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

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_56 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (5, 4), (12, 4), (12, 28), (13, 29), (17, 16), (24, 16), (21, 20), (21, 29), (24, 28), (25, 29)]
def r1sG : List Nat := [1, 8, 5, 12, 12, 13, 17, 24, 21, 21, 24, 25]
def r2sG : List Nat := [0, 0, 4, 4, 28, 29, 16, 16, 20, 29, 28, 29]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe0f8074
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000c0c0c0c33003300c0c000022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc033ccba300b65
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30f30a20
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (8, 40), (9, 11), (9, 41), (10, 11), (33, 32), (33, 35), (33, 41), (42, 34), (42, 40), (42, 43)]
def r1sG : List Nat := [1, 8, 1, 10, 8, 9, 9, 10, 33, 33, 33, 42, 42, 42]
def r2sG : List Nat := [0, 0, 3, 2, 40, 11, 41, 11, 32, 35, 41, 34, 40, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 19
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf90b99d8d28056b2d27c8c12d0ea6063bbba077aba27dbcba25de86f8b9b63d78604eeea581ead63575ad51c55749f6c4b5faed74144b9063f6517e236835fef28a371ed12b841120fce1e70
  | 5, 0 => 0xfaf1cf88f14aad25bda03d2abc0e117bb9e75b0c8d81998788bebc2454429f0f4f517d914d45e4873869959f36835fef1ecaff54126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a00000f0af0000000000a0a00000a0a30300000303f0f00000c0cf0000000f00c0c00000c0c50500000505
  | 0, 1 => 0xf0000000c0000000000303f0c00000c0cf0f0000000f00000000f0f00000000f00f0f0000000000f0000000f
  | 0, 2 => 0xf0f00000f00e0e00000e0ef0f00000a0af0c00000f0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1040b44948840950b4118204304a84104ae4688254608254604a844840841148b4104aa4484a84398254118a44188204
  | 4, 0, 1 => 0x184a8413c254488044
  | 5, 0, 0 => 0x3104a89388255024452200412ad069104aa01182549a4412aa4412a1522904aa0488204024412a01212a1229104aa9808255
  | 6, 0, 0 => 0x488254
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
  | 0, 0 => 0xffff8001d94777fe238fae22389a
  | 0, 1 => 0xe220077e223f0503fc0fafc00705
  | 0, 2 => 0xffebfedfd978fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdbd34509b91553fff34f0aab191b
  | 0, 1 => 0xd3c0003fbf3f5f02bc0a0fd40b0f
  | 0, 2 => 0xffc2eecffd3efc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 20
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfaf1cf88ed377dd7d5cfd886c7106ba1c01780ecbda03d2abc5bab33bc0e117ba940a056a8ff6ce3a239009b8d819987802877137f92c8017da013c76b3b80c8668ef89e4d45e4873869959f2071c0ae
  | 5, 0 => 0xde0dcf38c26cf6d0baa424b4b4f5a5f5b1a546b7a82f04c7859934fd7b039cff4c77250b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5a92665081
  | 5, 0 => 0x1140a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050, 42, 46)] (by decide +kernel) (by decide +kernel) low_42

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (8, 40), (9, 41), (17, 16), (24, 16), (33, 32), (33, 41), (56, 40), (57, 41), (49, 48), (56, 48)]
def r1sG : List Nat := [1, 8, 8, 9, 17, 24, 33, 33, 56, 57, 49, 56]
def r2sG : List Nat := [0, 0, 40, 41, 16, 16, 32, 41, 40, 41, 48, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [62917932220416]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa44885b9f1a4972
  | 4, 0 => 0xfda35008e5c35109e0a8eabe59b0075a
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000003000300030003c0c00000c0c000302030203020302c000c000000000303000003030303c000c000c000c0202020202020202
  | 0, 1 => 0x3030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0x51084754147506451304
  | 5, 0, 0 => 0x75104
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
  | 0, 0 => 0xfc04d1f30fffb00f3fb2e6d9
  | 0, 1 => 0x3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfccc73c3038c38cc3338c288
  | 0, 1 => 0x33
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbc812ecca7f82d97a2533b954b3af45d3aad88271ec2aee2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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

theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 40, 42)] (by decide +kernel) (by decide +kernel) low_56

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (8, 40), (12, 28), (12, 44), (24, 16), (24, 28), (56, 40), (56, 48), (56, 60)]
def r1sG : List Nat := [8, 12, 8, 12, 12, 24, 24, 56, 56, 56]
def r2sG : List Nat := [0, 4, 40, 28, 44, 16, 28, 40, 48, 60]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [61814108848128]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9e6391f7872987d57f38ca4e27253feb1b9eb79a19c518d4
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888800000000000444444462002200220022011000000110000008888888800000004444000044440002020202020202020011001100110011
  | 0, 1 => 0x2200220000000000000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x259143518472514251643541432104
  | 5, 0, 0 => 0x32514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf807ffffe0e03e006800
  | 0, 1 => 0xe001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff06bb7248e536896923
  | 0, 1 => 0xa5097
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
  | 4, 0 => 0xd3febf1acdd778aa729331ec5b2e585d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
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

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (5, 4), (12, 4), (5, 7), (14, 6), (9, 11), (10, 11), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (17, 16), (24, 16), (17, 19), (26, 18), (21, 20), (21, 23), (21, 29), (24, 28), (25, 27), (25, 29), (26, 27), (26, 30)]
def r1sG : List Nat := [1, 8, 1, 10, 5, 12, 5, 14, 9, 10, 12, 13, 13, 14, 14, 17, 24, 17, 26, 21, 21, 21, 24, 25, 25, 26, 26]
def r2sG : List Nat := [0, 0, 3, 2, 4, 4, 7, 6, 11, 11, 28, 15, 29, 15, 30, 16, 16, 19, 18, 20, 23, 29, 28, 27, 29, 27, 30]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2ca8617102570ff8
  | 5, 0 => 0xea902df236dd1a1314e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f0f0f0f0ff00ff0055555555f0f00000ccccccccaaaaaaaa00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xad446884
  | 5, 0, 0 => 0x1f2214568a7b945
  | 6, 0, 0 => 0x7b915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff00000e1f3c3e2bfd564566aa07000018118a20dd4caa83a8055
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffa8015e1f3c3f03f8044dc4bbaf0a801a59af31d91da201f80ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xaa7afa514b4cb9ee4737b9623af2fc8e
  | 5, 0 => 0x92b4184b599be9b2338dc3b73385d7e826fc623b1f16380d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc410000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50
  | 5, 0 => 0x822
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (5, 4), (12, 4), (5, 7), (14, 6), (8, 40), (9, 11), (9, 41), (10, 11), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (33, 32), (33, 35), (33, 41), (42, 34), (37, 36), (37, 39), (37, 45), (42, 40), (42, 43), (42, 46)]
def r1sG : List Nat := [1, 8, 1, 10, 5, 12, 5, 14, 8, 9, 9, 10, 12, 13, 13, 14, 14, 33, 33, 33, 42, 37, 37, 37, 42, 42, 42]
def r2sG : List Nat := [0, 0, 3, 2, 4, 4, 7, 6, 40, 11, 41, 11, 44, 15, 45, 15, 46, 32, 35, 41, 34, 36, 39, 45, 40, 43, 46]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 14
  | 5 => 209
  | 6 => 183
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa658617f959f1a7c82fefd5c6727c38b735157dacebd891a336aa009edffab285eb4cff5e58cb794cdb5dca3e46383014d0ff831049e681
  | 5, 0 => 0x4fb1a4e84eb6746a4d9c35394d70eb764c921bc44c2944254bf578e0492b551948dd25c2487265d747462b53474473a04736db70465417d642bcbe4542b3ffe63e353e473e2c55fa3caa2d903abe382d39ad88ec3925e60536e4258f35a2d5932e4fc5ed2dba4b2a2a05c55e295a44d2284016cb25de69f025d86e0e21cebffc1ba64fcf1a0abc5e18800812183d1b9217e430ae1732911e17206782171b592b1661ba111583070314ef6d5d149a1db613fff4011265ac170ec586f80ebb393f0e10540d0cfd36fe0cabf7bc0985cd8207d831ab06bd4467056b850705395f5b0485df1f02433a5b02358f0c0231169100f83cf200d9f5fc0062d5420038241d
  | 5, 1 => 0x9c588df89bcc4e199833a1b6954fc74a92c6052d8e72b1418df48f2b8d814a6b8cd86f6b8cb0735e8c322c8f8b1fc6ab8b1b0bd68b1456c489b2845285144045843d42457f9836f87ed27b157d3d645178b5aef677e2551f770e328a76b18e8f748c9cb873bbc5ab7034fac66ff0b37f6f57879a6f130c416ed965846ed6f5266e72b8436d675a206c7d25506c7c46406c1544d96bd9f0546b9134b16acfd23f6a51b02969f6f6d869359069691d2322665f9d4765c7bfcd64570601643dbd3b62f8bb2962756d4161dde3ce611226aa5f21cee65eb5baec5e495eb15d5067ee58c72b78586b5fe755db0b85554cccb0543f761d5309da0c5119d11f50438364
  | 5, 2 => 0xe8bd0804e7b08ef1e7330572e701aea1e56ab578e547c4e6e43552a9e390beebe0e3001de045b025dc5112ebdbd590bdda4868a4d8d053bcd65a7abfd3982f3dd336b3bcd2f55dd5d0917d70cd2b8a7ccc6a28b0cb9b85fdcafee417c933fbeec7e684fac5ea423bc51e9ac5c3fca8fbc3bfa4c3c35ecf9fc1a9e758bf6f2d1bbca2d123bbb2d713bb25fc78ba93a7b0b99cb93cb9844959b7ebf731b371c3aab2b85cc1b18a3cdfb0f83057aff5503bacf24c17ac108004ab8006afaac502f3a9834fbfa934affca696536ca601c7a3a551dcf8a4cfe5d7a3dc10a3a2c9ff05a23c94a9a1fcaf6aa1708b49a092f0ab9fbe80ec9fa8fe1f9f461f919e105a44
  | 5, 3 => 0xfe61d058fc96f5bffc3a064cfa481c1af8df4076f823fef6f6f39cd5f5f1eb31f4e4ca5af05d14ffeefb0bf2eb8f2a81eb185a3deadb5605eac7fd8dea0a7ef8e9932b91
  | 6, 0 => 0x4b8a6aaa4a9c29114970cc8e4617139e45dc8d8145812a0a448d110c43aa6ef0431312cb42c4c11242be05b73d9fbbbf3c699caa3aad941436dbc10036b08dcd362a5f563602a4dc348c7616315a125c30d6ffe22deb890a2d8b4cfd2a8e380129ce8d8628e2ba7d28b930c12540909423f7e92423941d5b2302ae7922bc7a4a21de4b0821c360112156b4952145af8f1f7033c91e8492181db20a241cc938b519fcdcbd19e066be194c083216bb06c915ea2fbc14abc5461255020711d71130115886ef0ffda3820e70235609e86dfb09c790d609bd6021097b227808f80a7c06a6168f06619de20641460f053fdb7b0514ee4f04e47804035bd33d0103ca99
  | 6, 1 => 0xa892be35a835d8cba7a8cba9a49e7f3aa3f6691ea3ae2370a102a0ed9fbe80ec9ee902d19e1212839db35b619d0893a99b8f49e194d83cf5929275c38f21860d8eb098a68bed52b38b7adb1f8b1456c487659d5886d2489f84db3f778338758a819f81f980538a1c7df55b907cf4cfdc7c8fff5c7c1ba1ea7b34c34d7b0c15be7ad601e678fd1a207764c7f8773b96547620d9db756727aa752a9aed73774c1c7337818971f6c4626eef96c16d13ab906b6a5fa76b4aab85697f6c836417500160e5074d5f8491825f21cee65ef358bb5cee5e055c1e4cd25bb97c5259b5b7015580c955532edde4523ed5f450e2a41a4f45f8dd4f36a8fa4cfa1b324c294425
  | 6, 2 => 0xfe2ebeb0fdc9ee30fdae0f0efc6d6beafa30de8bf92659b3f71d06d6f5a92930f32b91a4f1ebed43efb05c7bec224d2ae8457dafe36264dde1e8a0f2e14790c3df139509deaec489de5a4849dd60eb97db97fcc7da976febda8bdfaeda270f2ed69f8b11d4683e24d08351f3cef53eedcd6708c2ccb19334cc33711ecb17515ecaa52767c76efaa5c7510272c71db7fcc28be1d3c1d923f7c052c6c3bfbf85dbbc0fc686b98a0a69b79f8e82b784616ab751b9acb6213712b37fd439b2fcac0fae73dcb9ac515e29ab087c5aaa5426cca9834fbfa96dafd6a91e7c5b
  | 7, 0 => 0xfd188c86e9475e4de2354b11ddfd62dfd975ad84d37ae575d0d157b6a7be4e76a2db35a48151f4be7f3856a27bde9db26bca2ef067219c705b081aa8578aea253f42ac8c3c6da0a33c08d02314f99a1c14de6d04058fe465
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa550000aa55f3f000000000aaaa0000aaaa333300003333ffff00000000ff000000ff00f0f00000f0f0999900009999
  | 0, 1 => 0xf30000000000aaaa00005555ff00000000ff555500005555f3f30000000000ff000000ff0c0c0000ffffcccc0000cccc
  | 0, 2 => 0xff0000000000fafa0000fafafafa00000000ffcc00000000ff8800008888222200002222cccc00003333cc330000cc33
  | 0, 3 => 0x7777cccc00008888ff880000ff88ff8800000000f3f30000f3f300000000fffff3000000f300ffff0000ff00
  | 0, 4 => 0xf0f30000f0f300ff0000fffff0ff0000f0ffffff0000cccccccc00000000aaff0000aafff0fa0000f0faf0f00000f3f3
  | 0, 5 => 0xffaa0000ffaaaa000000aa00ffff000000ff050500000505ffff0000aaaaaaaa00000000f0f00000fff0fa000000fa00
  | 0, 6 => 0xccdd0000ccdd00000000ff00f1f10000f1f1c0c00000ccccf0f00000ffffcc880000cc88f3f00000f3f0f0ff0000f0f0
  | 0, 7 => 0xfaf00000faf0aaee0000aaeebbaa0000bbaa000000003333005500000055cccc0000c8c8ffff00000033f0f00000fcfc
  | 0, 8 => 0xfafa0000f0f0f0f50000f0f5c8c80000c8c833220000332200000000ffaaffff00000055faff0000faffffaa00000000
  | 0, 9 => 0xffff000000aaffff000000ccf8f80000f8f8eeee0000eeee888800008888ffcc0000ffcccc000000cc00f0000000ff00
  | 0, 10 => 0xffcc111100001111000000005555eeee0000aaaa88aa000088aa333300002222f3f30000f0f000aa000000aa
  | 0, 11 => 0xcc000000ccf2f20000f2f2ffff00008888ffaa0000aaaa88ff000088ffc0cc0000c0cc050000000500550000005500
  | 0, 12 => 0xff00000000f0fc0000f0fcff0000008800003300000033f0f00000f5f5ffff0000ffaaf0ff00000000ccff0000ccff
  | 0, 13 => 0xf0f00000f0ffccc80000ccc8cccc0000dddd0000000000fff0f00000fafafffa00000000cc8800008888007700000077
  | 0, 14 => 0xeeaa0000eeaafefe0000fefeffcc0000cccc00000000ccccff000000aa00444400004444ffff0000eeeeff000000ffaa
  | 0, 15 => 0xeeee0000cccc333300000000555500000000ffaa0000ff0000000000aaaaffff0000aa00330000003300ffcc0000ff00
  | 1, 0 => 0xffff0000fafaffff0000ffccff000000cc00ffee0000ffeefffa0000fffaee000000ee00eecc0000eeccffff0000cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20b05124020111054030110054020b0c044020f050440201080e40d01080540b05040a4020b080c40b08050a4020504094030108074020605044030201004
  | 5, 0, 0 => 0x240123050a50302011e0c517010822055032108050a50217010c045031b08050a503022008055020108051f50217011e0551d1c0108055021b08051a5030219050451817160805503021505045140201080c513020108055
  | 5, 0, 1 => 0x240215080550308052c0a52d022508055032f01322e5030231080550325080c0a5033008050a52f01082e1a52d01080c0a50208052c1a52b02012a0450302290805502172808055030227080550201080c265172508050a5
  | 5, 0, 2 => 0x31605040a539020108055023808051a52f1701082e5021605041a5021708052c503020137055240201230c503021b080c50108050a365030235080552f1701080c5020834051a5033308050a502171b0805518170105045
  | 5, 0, 3 => 0x42020108055034108050a540021608055030233080c5023f08051a52d0108050a50301083e0a5030201083d5020123053c5022508051a52d170108055031b05040a5170108053b501080c0a1a5021b05041a50302163a055
  | 5, 0, 4 => 0x31508050a50302161e055023305041a50301082e3b52f170108055034708050a50302460805502171605045030845050a503023105045140216080550201080c365020845051a503020105445033f08050a502010805435
  | 5, 0, 5 => 0x400201050452f1701084b54f0108050a54e0108050a5021725080552d1608050a52f4001082e5024d08051a502014c4b1a51701080c0a54a0149051a5024808051a502171b050450302160c0450229080536502160805265
  | 5, 0, 6 => 0x30108530a5030201055252f171608055030132050a5020132051a5021708450552b01082a0a514020105045030225080c52d0201080c502173f0805503025105045034d08050a50301082250503014c4b0a503021b0c045
  | 5, 0, 7 => 0x21701320551608050a1a5142f0108055034a01490c50302280504502174d080550217014c4b5032505040a54a1701490552d0105040a50201082a5550302165408524021623055020108053650302013d04502010504265
  | 5, 0, 8 => 0x2d02010805503025e050452f0108052655d0108050a55c021716085030201320c5030108055b503021b0512503085a050a503020b05045030208055951701080c585170108050a52f170105045020108055750302014b565
  | 5, 0, 9 => 0x105040a1a500020b080542d2508050a50265010805503014905645032f012e045030205042c503026308055022908051a562170108055036108050a51d0108051a5030160055f503024108055181701080c502160805365
  | 5, 0, 10 => 0x301080568502330805365400108050a5400201320552d01080567502010504365030248080552d0216080550316080c0a54a140149055036608050a53308050a1a5030233050450216080c1a503021908055171608050a5
  | 5, 0, 11 => 0x3010c040a5170108056c5010805260a5021716080c503011e050a5026b08051a502010c041a5035c021608502011e051a5170105040a56a0216080552b02011e2a502170169055140108050a5170108055851d170108055
  | 5, 0, 12 => 0x302470504500020b0504403021632055700108051a5400201080c503026f080550302166e055032808050a5022808051a503023f050450233080c1a52508050a1a503022505045034a16490552d0201050450302016d055
  | 5, 0, 13 => 0x2f170132055
  | 6, 0, 0 => 0x30201050c04603027301080562b030108050a62b020108051a6032f0108050a6030201080c726030201080c046180302160805624030201080c6032f020132056034a0201080c62f020108051a67103020108056032f170108056005d0201080550217010805046
  | 6, 0, 1 => 0x30108050a1a603020108490c600023308051a5750217010805602014c08051a600030105040a503016008050a6000217160805500020105041a503020108053c6021701084905603022508050a62d020108050a60302010822056020108051a74600031d0108055
  | 6, 0, 2 => 0x140201080552b030201080c60378020108056032f0201080c6030201080536600400201080552b02170108056030201080564618030201050462f02170108056030201770805600030216080c503014c08050a603020108055560302761608056030201052e046
  | 6, 0, 3 => 0x302014c080c6037c020108056030201080c1a6000302010c045020108050a1a603170108050a60002010805265020108051a7b60217014c08056000302011e055032f0201082e600021701050457a0302010805603020108057964a140201080560302015408056
  | 6, 0, 4 => 0x30201080c7d60375020108056002f17010805503021608050460302014c082e62403021608056034a0216080562f40020108056030201052a046030201080556600030228080555c021701080562d0302010805603020108053b600032508050a5002d0108050a5
  | 6, 0, 5 => 0x800302010805600032f01082e500030208052c5030216084905603010823050a6032f0201084b60302017f08056030108050c0a62b0302011e056030201080c0a6020108050c1a603021701080c6002402012305503020105047e602170108050a60003021b08055
  | 6, 0, 6 => 0x30201820805618030108050a62b03021608056000201080536518020108051a6032f021608056030108052e0a600030233080550302018108056020108052e1a603020105041262403020105046034a020105046000108050a1a503020105047960302016008056
  | 6, 0, 7 => 0x30201080c586000301080c0a5032f0201050460003021b0504502170108052e6000201080c1a50302164c0805600170108050a503021608051a6034a2f010805603020108230c6030108050a5f60003021605045034a02014905602170108050c6035c020108056
  | 6, 0, 8 => 0x3020105041a600030247080556203020108056030108052a0a6030108054b0a603010822050a6000302084505518030201080c6020108054b1a60003023f080552b0302010504618021701080560003022508055002d02010805503830216080565d03020108056
  | 6, 0, 9 => 0x4a020108051a602170108054b6002b0201082a50384020108056020108051a366030108050a5060003024d08055000302014c4b500034a0149055030108050a67603021608050a600021701080c5242b02010805603021716080560302014c050460003021508055
  | 6, 0, 10 => 0x2010849051a603021608230562d030108050a603020108056c6030285010805603020105040a6030217010504603010805040a6001817010805524030108050a6034a0108050a6030201080558602010805041a6031d020108056000302013205524020108051a6
  | 6, 0, 11 => 0x24021701080564a0217010805600031608050a5870302160805603010849050a600021608051a58603020108056
  | 7, 0, 0 => 0x3020108050c603020108050a603021701080560302014c0805603020108051a600030201050452b03020108056032f0201080560003021608055030201084905603020108050462403020108056034a02010805603020108052a603020108054b600030201080c5
  | 7, 0, 1 => 0x2170108055180302010805603020108052e600030108050a500020108051a50302010823056
  | 8, 0, 0 => 0x3020108055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc00380000077332a8ee7777ffc0001c47fea870f8780001122
  | 0, 1 => 0x3be66ab88002af1199aa1dc00003b8015788fffff118888
  | 0, 2 => 0xe2000003bfdbd47700007100000e2000003b99957883bbbfff88dd
  | 0, 3 => 0x3ffffc40000388ffd571000001dfefee007fffc00fbd17ffffaa
  | 0, 4 => 0x1dfe1ea3bffffc77f87afff8888e2000003b9995477f87a8e1f7f7
  | 0, 5 => 0xffffffe0019803ff002af10090affcccaa3b8000070fffd001f6a0
  | 0, 6 => 0xe231110007fea870f8f900188881c3ffffc46222070fbf90eff0f0
  | 0, 7 => 0x1c3ede03b99954773bbb80077770000001c460203ff002a8e1f8f8
  | 0, 8 => 0x1dfe1e0387c3c000c0400ee7777003ffffff8000077fb7affe0000
  | 0, 9 => 0xffc00abff8000070f8787ffeedd0000001c47feab88c444001ffaa
  | 0, 10 => 0x3ff54000448800ccd57fe66551dc00aa3b9995477f8780ee0055
  | 0, 11 => 0x3bfdbd7ff00007fe66551dc00aa006020388048571199aa
  | 0, 12 => 0x1dc0000387c3c38800000ee00551c3f3f5ffffffc7700007ff88dd
  | 0, 13 => 0x1c3e1ebc46222388ccd500000551c3edebff800038800000ee0055
  | 0, 14 => 0xfffddbbffffbf788c4440018888e20cc01c462223fff76ef11ffff
  | 0, 15 => 0xfff11103b800038800007ffffaa000ccabff99800003b91711ffaa
  | 1, 0 => 0xfffedebffffeab88c4447fffffffffffffc47ba2388f7447ff8888
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x575dd777a554016677221aa5533ffeaa01e27fc0270f878366bb77
  | 0, 1 => 0xb12aa00b3112efc4aaffd3311bbbd6aa001d803fd0a557fe55aacc
  | 0, 2 => 0xf12aa01bb7fbd376aa007dd5500f9bfe8822110032a8019e23aa33
  | 0, 3 => 0x177956a913e6ffa27cd5500bd7ebe6002abfec4fa807ffff00
  | 0, 4 => 0x9c7e1e61daabfe7bf87ffffffcccaa0000bfbbbfe72f87a4e1f0f3
  | 0, 5 => 0xf9bfe88a23b803ffaaff912010bffffe88b31100270fd78689fe00
  | 0, 6 => 0xcef55fe002a802f1f8f9c41aacc9c3f5ff916a912f4faf84f7f0f0
  | 0, 7 => 0xdd3fde0b73bb31e67fa200000330640177956ab13ffaa99ce1fafc
  | 0, 8 => 0xddbe9e13cfc3ef22d56218855000015489ffd56ef7fff7ffcd5500
  | 0, 9 => 0xffeaa89ffd573372fd7a6ddeecc4895489f77ff3300d500481fa00
  | 0, 10 => 0x1559848844cc00005deddee4448954886a95402f5faf80440044
  | 0, 11 => 0xa801993a7d3c3ffffa27cdff444ed55ff15683308000805011100
  | 0, 12 => 0xec00013d7c3f3c4ff8002200339c3e1f7ffffd127ba800677aaff
  | 0, 13 => 0x9c3e1ff916ab132ad57f80000ff9c3f5e9fb5540322d52203200bb
  | 0, 14 => 0xd9bdc89bf7fbf3eeffe6000aaccf13fe010440223ffffe6789ff44
  | 0, 15 => 0xdbbdd986a954029988807cdff000015489ffffc00c42a807ddff00
  | 1, 0 => 0xfffffe9fffff33c4ff807ddffccfdbffe9a27b8036ef7667ffff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 136 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 136 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 136 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 136 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 361
  | 6 => 287
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc3a064cf2326783d449d04ad1d5c6c4c2ff168dbbb2d713b16a0d13a318c1e882ebc77076ade6443071497622d4d43b0c542e91
  | 5, 0 => 0x2bb2d5802a1e13e32995cecc2912fbdd28d7325828bc1549289564bf27fed5cf230c7f6c21a110342156b4951ec0b0751e7eca201d1736491c774be01be856001bc9bf551ba1ce101b8af34b1aa6f51a1900d97d18dd5d5318cf6efa18874a971816d87e174209fa172f4eda157e599114c485a014b43bdc13ee7a041399d7a5135267761302e71512b8843f122f9d3b1203614511fb318c11d711301187e5fe1187b917109e83bb0f8615460f12224a0ef0a3e40eb7f6fb0e523bf10d38c26d0cf639770c8331250c678d7c0ac925d609e9bf3609a4fad8091e23a405ff9bda058fe46504048be2035bd33d0210aac3020b8c0501c6490e00b3c624000a5c54
  | 5, 1 => 0x54db774d5453842c54419416539f991b52dcaa4c525e4069523ed5f451757f4a50f766324f8eddfb4da3bdf14d38adce4cfa1b324c8824704b02de1c4ac2131848bdf19b48410dbe47fc24ae4557fea744f99397448d110c44363c4043e3027642c4c112429c5b87419d3de4408a4be73ef56ef33cedc31b3c16750c3ba04c273b576e793b2c592b3ae4e8fc3a9251ee3a4b05c539516c6038b7ae7d379e655b371896cc36dcd79e3685d179362a5f56360bce743605aee435c3866135385a853328f44832b5014c329408b03187bd5f30b0a52a2ffcba192fc983b62e1d84272deb890a2de775952cde324f2cc102a62cbbebb72c8ca88c2bd85e3c2bc397a4
  | 5, 2 => 0x7ef8698d7edb54bf7dd0e4937be4f1047bde9db27b321aa17a3a3fb279aaad7779691a9678ac52a57889e7b876efb9c774b2041f739aad2170507321704bb6de6e8f88eb6e4a127d6e01e3476da300936d7b1e896d20bcd16cfeecdb6c1afec06affe4996aa67e026a1f0e266a11d46467d91b4267d2b1806799f1a566b9fe1564f23adc64964bf4644396d66417500163e50e3b638bcb0a63691bda62283f6d61e6ea5861758031616abfde60df8e6f5f9de47a5f5d58e05e81c4ba5e7105ce5d8d95d95d6467ee5c16f0fa5b3f2d405b3ce16f5b081aa85abb75ce5a2e05915935f2d858771c2f5819d318578f3b9f573bf77356cc50165616c69855209631
  | 5, 3 => 0xb3e08c40b1ef0574b133a249b11712a2b099bf12aeeb5503ad675019acce6adeac7e7982ab8713d2aac41488aa5426cca9be45e0a6ff5e77a6a9ff26a69047f1a674ab1fa5c2a7c7a54bb16aa541848ca49e7f3aa3b3bd6aa2b313d5a17f6f94a029cb10a025cc4b9fbc9ef99ed992ea9e184a1e9cb1171b9a420a7798adc64f98ac17c6982961c097ba55cc96ea092096c64699946490149437d5e292330727921e65e7921878a290f5ae67905e54f78e8150868e78881a8d90c3478d7e08278b778fc18b133eed8ae09f348a8b3caf8a21d7c088f470f7867ce0f086483c72856af7ba8338758a830037e28213e4d081920a2d8059acfe8014894d7fbe94af
  | 5, 4 => 0xe1974ddfe14a81d3e0ed3e26df93b781ddfd62dfdc0f871cda976febd9b54f97d98186fad975ad84d964ebced92bc5dfd875e647d81b3b5fd7f78468d6e37f8bd62f346ed3199558d2b5b570d26f781cd265aa47d21bd239d18f92c6d10a2f1bd08c4aa7cfc742ccce853c34cdddf4eccd944929cbfebefacaa23d79c9e25da2c994d2b2c85ef1dfc859f033c7110009c5b8295fc552e907c444ff07c44398a1c32ce110c2894aaec19da270c155fc66c07b9e0cc052c6c3bfbd2aafbe8e4a66bd7bdb4ebd1ea264bbf56ee7bbcc40c2baee0ac4bab7bc09b9aafa28b95abca0b820f796b7c2b786b73ceb6cb6213712b4d30745b4bdd8d5b4505e97b4481854
  | 5, 5 => 0xff96a043fed4d303fea83d4efd188c86fc8a108efa40bc3bf9f82bcdf95958b3f8ca3d27f86ce161f7bf9541f6a8664bf6a5d941f57e7fabf418ea53f3147394f2e6fb38f2cddaabf28c4242f180d3eef16e57f7efaf8874ef9ccd54ef389d0eef3886a8eed8a105eea3818fee8cbe39ed32041aecd5f276ec9100aaec2450a0ec198860ebe41d4deb1517f9e69f2c6ee6504001e62c29b0e3bda8dce330404de31a21eb
  | 6, 0 => 0x44653e40443e8d7140f974af3f84ea353f42ac8c3d6e2c573b576e793b28c1d23adc66a737397a4e3654b14c3645a90035ad773a35330ced34c0d03034aa464b348f193333ec86d533196ed130e710b82fddb75e2fbfb5e12f3d66202ece6e812d532f8b2ca0dbd52ac37c4c2ac1145c27ff330127edfdde26e19bf926cd203e246b0ba31facb8561fab471f1d31ca8b1bd883b61bb76bd81b5235001b02b49f17fa5bd4176629e41720d1bf16b4c83a166f1c2e15d538f714bc681a140214ae13003ada12a2c9fe117b9b0a112d08c50f49110e0e5476780d8a78630c3ad85c0bde243f0b6c025409dfeacd08e11f6c0628cfec05427a1e0352024a01e5f740
  | 6, 1 => 0x7fa40e6c7f3856a27e6ba8617dd631057cb1d1a97c3a39737a2ae742794e7baa7923caef7855a1387649e007759fbe6d7436c2fc735d5bff719924807167d63b70f3e33f70ac731070128fd96f37cccb6dfce96c6dadd9d66cee0d7a6ce020e06affe4996975341168028e1467243b1366e558d166782f3e662cdfd1643bcb12626ee82d6199633c607d672f5f507eba5e850c2e5dd3d9705d8703125cdb44d75b9f66a55ac8c95f59f7904e5929e4ca56bc4dd356b9031255d9e04755c9319b55659c3d5551b95154ddcc1a53e31fd35191496950d3c354506e7f2e4ec863914d81105f4d09940e4cf6d8ee4c7768a74a8c0fb4470ecbff460f770545e89c56
  | 6, 2 => 0xae223ad8addacaa9ad40e772ac6dc0fdac10d837aa0e7879a8640d78a848e060a82e3c32a8076183a7be4e76a63891bfa617fd35a58c2fe5a568b28ba426fadaa3a686d7a37fac28a1fc1bd6a1e0eebea145a79a9fa9b1759dfb7ec59d28767c9cf15aac9bc5e50598fa57c198c5d9dc9812195e9774e46f96ac9161966905739616634095b1f229958f6af2953c0382934b6f319292661f91de7b0e915af28d9082ffe2907824a98f977ff88ebfa1028e7b60388d9cd6c78d56c5b38d275eeb8d1813138bf6bb2a8b778fc18aafbc5e8a37eba78a2872cb8a2530878a1b0e4089bd03a7888d80a68872538e87ba674d875bfda4870a39e186e3004084b26fe5
  | 6, 3 => 0xea4fba2ae99dd526e7827e65e6ebda8de645f105e4de95fbe48d6bdfe34654cee1ccd6d3e179e4b7df5e157adf321008df16e2f0dce2d1c8dcbcbfbbdbed0874db51547ddab582fad8bda17ad7c2ee4fd6bab829d6b34f7ad628af5ad443cbc0d3ae3228d2ad1fe8d1e22b2cd0d157b6cfd813ffcfc0bdb8cf99e309cf73437fcf0cd2a7cdb1577bcc452e46cb1ed0afca851d4cc970225dc90b51ddc8dab24bc8bf8533c8a5e75ac74965d9c7228b2ac7195db3c70e3ce8c13f19d5c066cd23bdcaf761b9c6c625b970fc94b83c4765b656a56fb6522288b56b9880b317d927b2d69316b0f9a4b5b0b497b9b001872daf9cb6adaf1dd9bcae962dd4ae5171cc
  | 6, 4 => 0xff34a24cfe6d716efd31b98dfcfb5a7dfb6b3818fb2154dffb1f86a4fae6c8c2faa79ad1fa8c0fccfa629f43fa0b22b5f93e1e1ff8ccb0aaf69f542df4e5db48f4241e2af365579cf323c4bbf2cc3d2cf0fe842df08203e5f04eb8d2efe9e852ef72843cee27fc4eee03d179eba23452eb7fc965eb5e0fbbeaf55d81
  | 7, 0 => 0xef3886a8ec19ac9cdb303c9fcec1e1d5cb56f506c859f033bcaa8a54aeeb5503983672413b576e792c66de410bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x488804020202880608409009040220162004402900388059201100b1402201000042020000000d0805100a04c820164014402c8104805a042900a100e2016499040305320805a040900b14c82010501c402812008040407100800000040100c40285210805a205100c04c82016800c40200000004000000100000000
  | 1 => 0x9190402001004050a07100b200620162814402c50388040c05100904062016480c402d12108058a609008180e20168880402810088058203100b4002201208804028501880400400808000a10140814402c13008050207100a10022016280c402c80088040003080b208420182182402c531080424629008000e101
  | 2 => 0x3244040062080800c510100182202002044040042880800c8101001082020010440610629009040a20148004402c40288059205100b04022012081c402c90388050203100b04c820128814402850088050a64100b040a20128004402c10388040060080a140a201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3080008006080000008080
  | 5, 0 => 0x265099200044012208590023c00104385011a3058a1204400001c305
  | 5, 1 => 0x46884810000121100501f3414b023c7441c36000013424c81305cb15
  | 5, 2 => 0x4a13274c04b0012002800094b1e2690108122c29e00045131c01180
  | 5, 3 => 0x1e9879304056a526040a65808b02560951d00014810200b82341409e
  | 5, 4 => 0x62c02a53c20b0100015025e243001014f0040093005e043095c00108
  | 5, 5 => 0xc88033689808106213331e05900083ce8e1004102580408228a8e82
  | 5, 6 => 0x1ae8b0866084082ce5c330075a372e9c09602d84083e8130002597b5
  | 5, 7 => 0x4e5e017809a0202e562c22d01020c0809f4a5840d005841f02ec108
  | 5, 8 => 0x22441443f0c098230810d05042ac5408b0c1a583c07e099be7a58416
  | 5, 9 => 0x10be30516200800e2cb058a05f96461ca057251fbc028d034101de14
  | 5, 10 => 0x44000a3042280f9e51e4e173408279325bb2c28a08112a488902a382
  | 5, 11 => 0x14468982a21c001
  | 6, 0 => 0x402b964a95656a754102a9529012c800004b484204b4df250202908
  | 6, 1 => 0x2e200014a2012c5809054ab496081005017a894401b0940080150401
  | 6, 2 => 0x2e0acac405c05a5882a08a85c12d0222b8258041021080125b1652a5
  | 6, 3 => 0x1082a2cb4080202e22d2d020002c0552a2d58052a05880080b282a17
  | 6, 4 => 0x5a20b80025d601a8040ac0209053a808b8240b0154ad05f58b200b97
  | 6, 5 => 0x552a0800820be58b16080420b8140820be4a200daa804ba00220052
  | 6, 6 => 0x59512d34162ac17c5ea54002012000b0b88b25c4004b50058aa59602
  | 6, 7 => 0x5659036a9824afab881022b8005592880020b960096b17b05cbd5
  | 6, 8 => 0x15c1251022c17b40ab010506b97a5580a54000458aa96a085a08453
  | 7, 0 => 0x102040810204081020408102
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 3 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 209 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 209 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 183 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 183 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (8, 40), (9, 11), (9, 41), (10, 11), (17, 16), (24, 16), (17, 19), (26, 18), (25, 27), (26, 27), (33, 32), (33, 35), (33, 41), (42, 34), (42, 40), (56, 40), (57, 41), (42, 43), (49, 48), (56, 48), (49, 51), (58, 50), (57, 59), (58, 59)]
def r1sG : List Nat := [1, 8, 1, 10, 8, 9, 9, 10, 17, 24, 17, 26, 25, 26, 33, 33, 33, 42, 42, 56, 57, 42, 49, 56, 49, 58, 57, 58]
def r2sG : List Nat := [0, 0, 3, 2, 40, 11, 41, 11, 16, 16, 19, 18, 27, 27, 32, 35, 41, 34, 40, 40, 41, 43, 48, 48, 51, 50, 59, 59]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [62917932220416]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 44
  | 5 => 183
  | 6 => 138
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xefa4f3a0ebfd9aebe3a1673bdd4ee10dd927e20dd0ff7332cfdf06a4c3b14418c343cde0c18bd7acb91d0b0fad933a20abb94ab7ab305c0ba3c3a95699b9394a97cfee1a94b399918e4d0b617d2ca5217bd3215c78aaa764757a177b64550093604feeab5bacd4b65951602c57165d84564938c6514536d046a7804b4685e6a0403639fd3d6448703643a5d125ea9fc820e5000f20b889c71ae6ff611adbb467179242d80dba12e7083d1f80021ba4e3
  | 5, 0 => 0x57319b1d57165d8455982bfa5531319054bbf0a252f21bb65169ecd050a8b7ee5034b3544ede100a4de777ad49dda64347aad755473d611d4714368f4586913d43a850314281d5cb419fbf8f413af6e73d8a7e9e3c092f6f3b41196a3aa58c253a3c3ce73868b4d03858689d38239e01353afde233daebc633bc0080339b3ebe3390c35132f551bc329a2e742ecfceb22e836b442b81b59728ed2db8272767a722396a892090ef461ecd4bc31e43c5491b3f5d0d19c5d80d17a7b4c1175753111731754a16e9dcd916cfa21b1537d5f61536457e12ff8c051073af3f0b6e0f860a598b970874a9a6076bba990658de2f0598563e0488a4f103af9b2e0032d2e8
  | 5, 1 => 0xabf23783aba4c1fdaafeb241aac6ea6ca83ae7aba668c7f6a3d91b3fa34c523da26effaea026c5629f1dd3f09e9636349e3d16699cbbc73a9c48525f9c29cabf9bb8f4959b5823f099a882ec98d57ad897b45384968af215937300329324c0f592949db790a21d87904a863a8e4cb8cd8d92048f8bf56ba68b3b3cea87a9dac7862b9af785b1cd5d7fa29d8e7f7fb8ca7e214e5f7bf4df697b4628ff78a69db27587bc277422771f73b500e7715fb28770428898700b9e136d87d6b86d1a608069d086e0697422b6695eb0cd68e515a667fe672b663ac29864049ee3639728ab62834fb4611fac6a60c3122b609196155ed288e25de3f0375cedc32557976b86
  | 5, 2 => 0xff8a28bffe1a2d15fd911905fd0bf764fcd6b89ffc694267f8e44062f840a0b2f6d09d17f66326dff5869e97f3713710f154b552f0b75505ef8c025aef14c281ee6e9a44eda7374cecc1ed22e9a290fee906cd10e57dbc3ce494d43de3eb2284db9e1765db0f7688d93d53f6d7d33865d765c22dd7574a9bd5201694d437b43dd2ba3c77cf0c7e52cbfc655acbef2acccbdfaa51c68a05b6c4034cd6c28705b1bfddce8dbe1ab3f8ba79df97b9ed2077b90c042fb71c3dccb6c4a67fb6aec794b5bb3732b292bd3ab28cd7eab1591820b0e3cd33b0aa61b6af799cfc
  | 6, 0 => 0x68b6b4d46471f4645f4ab62b5edd3ff35e51666f5dd032dd59ec11cf572bcf6d56fd873c55c1b3dc53f08e0653de0391523241d6518fca974fc16e244c2eb4744bc13e3c4b7aca9c4a5987c149dda64349ce25c847f8c45246fc9e7343e5a6ea42a2a40c3e70bac73ce606333c342c3038685b0e385ec8e5380242eb3794ccb3350ab9433339936d32f551bc30d8cffe2f4793972e98dd2d2d2ec19c2397bb57214ab4032092ca611f65d2121c2b91e01c2883c71bc5544f1bad763619b816801757531116e9dcd915ba0beb15862d3b0fd568ce0fb6f6d10e9098fe0e5af45c0c77c7030bbb60490b8080060aebc7c90a625f7c091720e506b4a15703876782
  | 6, 1 => 0xee56ea99eb76522feac8395de7bf0257e5fda6bee5ece2a2e1f31a5ae021f484de2e8696ddc13115dc3fe1e6dc3b20a1dadc3e9cd88f1b14d5fe7452d4ec02b3ce1d5439ce10085dccbee9ceca0f6ac1c97e0056c84a408cc6ba47ddc5dd817cbffd4df6bf8fd7bebf2c1017bb78fa15b960281ab82ab85eb81bfaa1b66647b1b5f8d179b3e83135b0e3cd33ac2d6267a66c171aa5240f61a3954a7ca30732c0a2965c22a162d51b9f46535d9ed8dd2593b22b1592e607d590ee077c8f8041d08e622ab68b7667ce8850daf38747e9818663251d85c4d67085576038812576f38114018c7ac53416766ca3b674bf188e71f4eae16f4330c96dc3019c6d380ad0
  | 6, 2 => 0xfd61eb87fd1d9b12faca85f9f7ceb243f33df63bf210f296f0dd32cceec460d1ee82f3c0ee6432c6
  | 7, 0 => 0xff8168a2ff13f26aebb17d13cf7e460ec5e73fc9bc5f363eb5f0be62aec74b759d544d899545ce889374a8b29113e54389a9dbc06ecbae436cb2dc485bafac8c4638bc0343cbfcf30d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000c000f000f00f0f0c0c0f0f0f0fa0a0a0a0a0a0a0a00f000f000f000ff0f000f0f0f0f0ff000f000f000f00c0c0c0c0c0c0c0c505050505050505
  | 0, 1 => 0xf0000000f000f00303030303030303f0f00000f0f0f0ff0a0f0a0f0a0f0aa000a000a000a00f0f00000f0f03030000f0f0000000ff0f00000f0f0f00
  | 0, 2 => 0xf0000000f000300f0c00000f0c0f0cf000f000f0a0f0af0f00000f0f0000a0a0a0a05050505f0f0c0c0f0f0f0cf0c0c0c0f0c0f0cf0f0c000f0f0f00
  | 0, 3 => 0xf0f00000f0f0f0cf0a0f000f0a0f0af0f00000f0f0300f0f0f0f00000000a050a050a050a05c0c0c0c08080808c080c080c080c08f0f000f0f0f030f
  | 0, 4 => 0xf000f000f000000f0f00000f0f0f0a00f0f0f000f000ff0a00000f0a0f0af0f00000f000f00f0f00030f0f0303f000f00000f000f000030300000000
  | 0, 5 => 0xf0f0f0f0c0c0c0cf0a0f0a00000000f000f00000000000000000000f000ff0f0f0f0c0f0c0ff0f0f0f000a000af0f0f0f000f000ff0f000f0f0f000f
  | 0, 6 => 0xc0d0c0d0c0d0c0df0f000a0f0f000af0f0c0f0f0f0c0ff0e0f0e0c0c0c0c50005000500050000003030000030300000000f0f0f0f00000000f000f00
  | 0, 7 => 0xf0c0f0c00000000f0f0f0f0f000f00a0f0a0f0a0f0a0ff0f0f0f0f0a0f0ac000c000f000f00f0f000f00000000f0f00000f0f0505f0f0c0c0f0f0c0c
  | 0, 8 => 0xf0f0f0f00050005f0f00000f0f000ff0f00030f0f0003f0f0f0f0f0c0f0cf000f000c000c00f000c000f000c00c0c0c0c0f0f0f0f00f000f0f0f0f0f
  | 0, 9 => 0xf0f0f0c00000000f0a0f0a0c080c08f0f0f0f0f0f000fe0e0e0e0e0e0e0ec0c0c0c0f0c0f0cf0f00050f0f0005c0c0c0c0d0d0d0d00f000f030f030f
  | 0, 10 => 0xf0f0c0c0000000000f000f00000000a0a00000a0a0a0af0c0f0c0c0c0c0cc080c0808080808f0f0f0f0f0f0c0cf0f000f0f0f0000005000500050005
  | 0, 11 => 0xf0f0f0c0f0f0c0cf0f0f0f0003000300000000a0a0a0a000030000000300003000303030303000000003030303a0a0a0a00000000000000005050505
  | 0, 12 => 0xf0c0f0c302030203020302000000000000303f0f0f0f0a0a0a0a303030302020202f000f000f000c0000000000f0a0f0af0f00000f0f0a0a
  | 0, 13 => 0xf0f0f0f0e0e0e0e505050500000000f0e0f0e0f0e0f0ef0f0e0e0f0f0e0e80a080a080a080af0c0f0c0f0c0f0c00000000300030000a000a000a000a
  | 0, 14 => 0xf0f0f0f0a000a00003000300030003f000f000a000a00f0f0f0c0f0f0f0cf0a0f0a0f000f00c0f0c0f0c0f0c0ff0a0f0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1e0428441a5408540c080804280809342408085422080854200808541a147044043c28e41a3008b4140428440404289410080804041c08540c04284406080804
  | 4, 0, 1 => 0x3e0808541a780854100828e41a0400443a080854043c0804060828e4385009b41a08d0541a08c854300808541a0800e4045c08542c0808541408080410080854
  | 4, 0, 2 => 0x509c0854040402044c08085404042a541004284448080854460808540604284406300854440808542884085402142204
  | 5, 0, 0 => 0x4b408564a5062d02154a3404042a945a0403355ea008508a7008508c946810a118a821e042b15280808060abca0100114a2e04642a945a042ac556501010aa341010a015514021422a950042845
  | 5, 0, 1 => 0x28080bb0aaa4a010a114a2e0414729c7404284538201010aa001010a810e28041472af1408085538e41010aa19c0202154e280200229c2809b85538d808508a71a810a11400d040402145a042845
  | 5, 0, 2 => 0x39181010aa722820215400304042a44290c0855281470462aa01010ac54a028604028284042b15290408508a5062d32154a0c022d8a940414740528fc10100af868202154e2802f42abc28b40855
  | 5, 0, 3 => 0x9aa008508a004020215068298042a94052c085528b408566a7250202154e02020192a9700808557c516851ca3410100c54e1405242a9404042b051a0808508a3460202154a02021642c728080855
  | 5, 0, 4 => 0xa4e008508a341010ac14402021582942a042b1528b808508a728810a114a2d0a38229418b428e550096810aa096c202154e14022e82cf70080855283168116a7140c02154e42021422949c080855
  | 5, 0, 5 => 0x181010a8e1702021554940a3822a928042d6552a01010aa501001cc54e0d04147294050408051a08085aaa52a010a114a5418042aa92808080538281010aa5012da6154a010b00229418042c05
  | 5, 0, 6 => 0x2808085b6a70142020145020216d2801408085438d41010aa501051cc14a0234158aaf5008085528080d9b0ae008508c54a0232158a8804042b15395c08508a341010a2d5c02021602ab28042845
  | 5, 0, 7 => 0x280808080a7010f02154e280a3822df70080855a4e010100a517020201400d0414723e70b4085528096801caa4a2d02154a2d021682de28080855385000e08a71402020146820216ea9c04042dc5
  | 5, 0, 8 => 0x700b1010aa501010b8554010a118a94021425a5280969a0ab801010ac55c2d0214229404b4c85570316810aa70a1a0a114e1432142294a8080805280400462aa4a0202154e0d0214229418b808b5
  | 5, 0, 9 => 0x7008085cab90682021546820a398a801a04284428b408008a5062d02014a028216d2cd5008085500087810a8a5c010a115c0202018a9cae080805280428460b90a01b2114e1404171abe28b40805
  | 5, 0, 10 => 0x38500bdd0a51f810a114a3f18042ab804b40805525008008a71c01001141010ac98a9404042e75383410100a3410f02154e14041732945a05e855700808560af8a430215578d04042aa85a042845
  | 5, 0, 11 => 0x70a01d61146ea04042aa9280828e52808085d2a521810a114a0c86042a94040405a5
  | 6, 0, 0 => 0x516810a11401418b4085529a81010ac5b21c2804284638501010b698e140214268600e01010ac54e14da08085638e012d02158e140216c8460072b8202154e6c700808565270a010a119794050c0856385010100c5803e28b40855
  | 6, 0, 1 => 0xe012d0215721c7008085600a4a010a11401c70042845005010100c5401c1a080855385012d0201979404b4085638501010ac18e141808c8565e70a010a11801c280800e5280808500c59e1c2808085629a9f820215b21404b40856
  | 6, 0, 2 => 0x38506020a399f1404042b165f90a020215801404042b050190a020365402f280428453850602022da21c2808085628096810a018e140214004638501010acd8a6a04b4085600501010b695f1c280828e638535010a118e14d4300856
  | 6, 0, 3 => 0x385017102158a7004b40856280808508c58a0c04042b1600714010a11579c28080806debca02021580001a08085438500bd0a11801404b40805c870a0202018e14040406e638501430215801c28040045295012d02158e1404147046
  | 6, 0, 4 => 0x341010ac55f1c700808565270a0202158e1404042d0600bca0202014a025a042846283012d02158e1418042846280808562c18014050c08553853502020180147e0808557c5012d0215801c700808057c70a010a118a0298042b16
  | 6, 0, 5 => 0x5e5060202158a0202158dd600a4a0202155f1c2808080639cdc0202158e14e4080856280808516c5b79c280808567cbca02021594940404284638e01010a118e381808085628096cc02158e140414731600701010ac94e1498042846
  | 6, 0, 6 => 0x385008509598e1405d0085638a01010a118a025a0428b63852a0202158e14021423165e501010b698e1402145846385010100118e1418080806a471c020215801404147315385012d0a39801405040855c870a023415979404042846
  | 6, 0, 7 => 0x385062d0215801404042c0538538810a1180527008085538e01010ac580145c080855005012d0a39721c280828e638538020215801c28147045007140202154e1404042d8600701420215401c283008b5283170202158e140405e856
  | 6, 0, 8 => 0x385010100cd979404042b1688bca020215bb1c28080856c8501010ac58014a8080855005008508c54e145a04284638501010ab18e1404042f56
  | 7, 0, 0 => 0x70a020201402f2808085538501010a018e14d40808560071c020215579c28080856005012d0215721c280808560070a010a114e1404042d9600501010ac54e1404b408560070a020a394e1404042b1638501010a2d8e1405300856
  | 7, 0, 1 => 0xe1404042846385060202159f1c28080856
  | 8, 0, 0 => 0x1c28080855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xebe3afaffe3fff551d565141c505fd9ffffebe3afaa262888aae2a9a
  | 0, 1 => 0xe983afa5d9d777fd83ffffffffff4101060fd83f77027c005fd83ffa
  | 0, 2 => 0xe983a72e983afaebe3ffffd83f00551ea9affe3ffaebe3afaffe3ffa
  | 0, 3 => 0xfd83ffaffe3ffffd83f72fffc0004101060a260000a262888fd9ff77
  | 0, 4 => 0xebe3a00fd83fff167c505fd83ffffd83afafd9ff77ebe0505001c000
  | 0, 5 => 0xfffe888fffc000ebe00000000505fffed8dfffc505fffc505fd9ff05
  | 0, 6 => 0xa262888fd9ff05fffff8dfffe888aae2a9a001c0770003fff0003afa
  | 0, 7 => 0xebe0000ffffafa551d565fffffffa263afafd9c000fd83f9affe3f88
  | 0, 8 => 0xfffc000fd83f05fd9ff05ffffafaebe2888ebe3a88a263fff141ffff
  | 0, 9 => 0xffe0000fffe888fffff05f77fdeda263afafd83f00a262a9a141d777
  | 0, 10 => 0xffe0000141c0005501565ebe2888a260000fffff88fd9ff000000000
  | 0, 11 => 0xffe3f88fffc50500015650000072141d7770001777551c0000002a9a
  | 0, 12 => 0x3afa5d9d7770000077fffd5655d9d565ebe3a880003ffffd83f65
  | 0, 13 => 0xffffdedaae0000ffffffffffffed141c505ebe3afa0001272141c505
  | 0, 14 => 0xfffd060141c505ebe1060ffe3ffaffffafab67ed8dfffd565
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc2030a0fe2bfafd31b4e43c2cf0ffc2ffafc3d30f0f22bcac2ce4b1b
  | 0, 1 => 0xc0030a00dd4353fc03fafd3db4f4c3130e0fc03f0303fc05ffc03fa0
  | 0, 2 => 0xc003000f003cacc3d34f4fc03f00d318b4bfe2bfacf22bcacfe03fa0
  | 0, 3 => 0xfc03facd3d34f4fc03f00fffc050ef37bebf22b4a4d20b4a4fc2ff0f
  | 0, 4 => 0xc3d3050fc03fa43ffcf5fd0034a4fc030a0fc07f03c3d0f5f01d4050
  | 0, 5 => 0xffffcfcd3d8050c3d00500000f0fffffffffffc454fffcf5ffc2ff0f
  | 0, 6 => 0xfe2ffaffc0bf04fe2ffaff3fbcfc00c001001d40530003faf00030a0
  | 0, 7 => 0xf3f8050ffff0f0ff3ffefffff4f4c2030a0fc2c000fc03f0bfe2bfac
  | 0, 8 => 0xfffcb5bfc03f0ffc07f03ffffcfcc3d30f0c2030a0f22bfaf3c2ffaf
  | 0, 9 => 0xfff8050d3db4f4fffff5ff33bcecf22bcacfc27f0bf22bfaf3c2cf0f
  | 0, 10 => 0xfe280003c2c000d0034a4f3fbcfcd20b4a4ffffffcfc2ff002c24b0b
  | 0, 11 => 0xfffbffcfffc35300034a401d00500c043030000303d3180400000b0b
  | 0, 12 => 0x3cac01d00500000003ffff4f40dd4050c3d30f000034a4fc03fa4
  | 0, 13 => 0xffffcfc2ce4010f3fbcfcff3bfecd20b4a4f3fbcfc00000001008404
  | 0, 14 => 0xffff0f00c04303c3d30f0fffbffcd3db0f0fe2ffafd3db4f4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 119 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 119 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 119 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 119 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 31
  | 5 => 334
  | 6 => 303
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf73cebd3f1517913e7bc52bde582c6aad437b43dd2d8e6c9c37aac6cbe72aed3bc665a3eba593826b9f0bef5b905b342b8992f3f95890da086d37449862b9af77dfbf9737a0caa6c782f01696a750707572bcf6d51e6d133510278d24897c0bc419fbf8f3a6f4b7c347272062b81b5971926e2c918e255340bfbfeda
  | 5, 0 => 0x376fd85836ba2bea346c4e293320d0333221364630c6c19f2e98dd2d2bd0ea0b2bba153d2ac759e12a1210ca28e935ec285a5d1527898a6e27882bf826280fd8259af4352599136c253c66e62520032624b6017624488b3e21013bc420322cff1fd607a41fc687291e54090a1e03d84a1df125b31de604c91a8a1ed1176a357f164e919916215af115a322ad1484034913d3f57e1371f598135d18e512481e551171396810e615e70f0260ba0e60bc6f0c5f58170b01ffb10a21b2010970e87a096a712208edb31d0875fcf0082e950207e295680799491b06c1005b053ff4f804d80430048d7b8002f5773902eec3570267331a00c5ef7f0082199800190844
  | 5, 1 => 0x6e7577b76e5a87dc6b49cd8f690e5af1690212fa686cd28f670125ba64f39de364d62f56641386e26320624162c893e9615f5262602b92985f812e6d5f26cc2d5e51666f5e4d6ea35d98a8b75ca93db85c5b867e5bafac8c5b3de4d059b7eb29595a008b58e68e06582dcbd8581b4b7257efa3195740e1e454becfbe535d1e795347686951b6c71851417a2650ea88c750bd95774fdb9a334f6356314df20d0d4d0f90e14c4d4e174c170be74c1250dc4b316cec4ab779ef4829327247dd7ae047d2e68b464493ee4603a9e645ff56eb44f886f0447836e84400fa37436b53853fb801293ecea9d93ebe3e683e6133a13c4029233bb7b05a39cd02bf39209e72
  | 5, 2 => 0x9cb7cf6e9afea2c39975d7749727efdd967b719a955f0ee09545ce8894a61024948803ac9375e46c932930899207d32f91d5dd5191c3edd491c11dab9179596a91715b769113e5439107b4e18f73fa238f5122198e622ab68e2319bf8c8674768b79f1ac89f419f1899bcdb786dc2e9486a5b2dd86383ca585ffff63857f91168515a6e084c78ee8845a18b083e5ee9a8330e103829c304582042e6781b805158192d85a80cc048b7e50c0867db323317d861bd07d78a4367d390aa47c729c917b8b2ba97b67e29d7ac53416785405cf7731055c74bf188e746c2d52734b89fc730bc701728c7121716c746f70f7a359703a440d6ef2d4276ecbae436e76d6a3
  | 5, 3 => 0xc2655f15c24c7e57c217b8cdc16eb390c16c6460c11a98cdc1069110c0de2a63c04ea3f9bf00066ebd61f640bcf9f9d0bc930a5fbbf07c9bbbe54403badb6f9fbac442b4b92c060fb82ab85eb7eb7bbbb74de21ab747241eb73e619fb6097297b5690029b568a009b4dc4afbb4999669b432bacfb40706ceb3b99276b38994f1b37a3893b3460e5fb0153d82aec74b75aea4a4d8ae877c75ad32a242acbe4a29abdc813aabbad6b5abb4f091ab6370f4ab4b065baa6be19ea96f1a36a92959a5a80dc5eda80cf89fa7b6badaa69774d8a5d896e5a5c2ec18a441e4a1a3db0f5aa243b188a1366c63a0658d93a06280fe9fcf81cd9e95f3639e7984d39e7293a8
  | 5, 4 => 0xf41ce7dff3d360f4f223f341f210f296f0fd1e05efef908cef51c8bfef290268edcc4aeded4fb472ece23e3aeb76522fea8e91b8ea1393e2e9c83045e9931083e8356fede7bdaf0de76617c0e6c8c43ee5ece2a2e4c1ab10e296daf9e2457025e22f5465e1225e32dd9b534edcdcf473dc3fe1e6dc0d00b1da4bcf3ad97fc8e3d9539bc6d8ae69e0d82d45c9d7c134d1d76a98bcd73bb642d65a8814d6440ce0d5e303f2d3ddbd8ad36e9d64d35782aad345ee2ed31070efd1d34a73d1a9c82ad046236ccfe93a7bcf7e460ecd9b38f0cbb75136ca3bc98eca2b79edca0b9c25c9e5be5ec80953f7c7727fe8c6d5942dc649a212c5e73fc9c51013a8c331efb3
  | 5, 5 => 0xff6fa0fbfe84211afce7d46cfc94063afc0bc481fbea74eafa0df30bf945d06af84947d2f6cd5307f5b184e9f580bec4f454351ef42597fd
  | 6, 0 => 0x2fab22d72df7e5342c72e1272c4877812bad960a2b7939922b535bcb2b11d46e2aeca92929dfe90329cf7215296ec67b295980a8293946c128ec0a7027a96b34253f1e2e24bd8a78249d6108240767322360fa3921c98ad1213b33881f67255c1c69f4651c610f1f1c311d641c2d5a561afd6b9b1a7060ed1a6da0de19e7fa5f19c45e54170178b3158995191550288014ecd21f13d1fcd712edf1a312948b9b128d66fb125ffa721227ae881036f8d60fed498e0f0260ba0e6d31dd0e310d2b0ca2ad550ac4896009310292090c821006a72c5f04942e540447e24703b10fe603506c9902c3087e02b60a5f029e0a3400e4e489008aabbc00667d720062450f
  | 6, 1 => 0x5cf4d2525c28f7885c2420f95b25c0045affdcdf5a1c09195921b8ea59092ccc58f1d00355b5a91d55576950541ee3ac51cc39015096e8204db527d74c2c264e4c0bcfb04a25c11449a5ccad494e4b354926cdbd47fa179c4638bc0344c40fa4444636414370c8e142ab7d4b42ab3da942a77a9b41778be0416e5c28408ebacf400634443f6af7753f6479383ecca5da3e7591563de9876c3d5622633d45a29b3d1938443cfbeaba3cee81e53c55fb053aa69dd83a9ef4f8396d0f6e38c9eb16378eeb793746d54d36af15f835359f9534996d143483af6e3452812733a9b2a933577ba031a80ded3107eeb330d9886e308138b13060454f305ed37a2fd60929
  | 6, 2 => 0xa2a47ceda15648f7a01711039f150c9a9dae82859d44e6819d1f6fec9bdfa12a968af44e96800abe961dd611949eeb84942a331094177c4093621e3d92cc13e392590b099257979f907948c58f97c61e8f5fb4df8da572488be91fc38a001e738902944a8587c49281729c497eb9f2877cdff2217cbd1d137bb003667b0a16d17adef91e7a8281b17a118aad7990861f754192eb7493c4e0734caeea7348ebdc7344154d7218fd217010d4096ecfc86e6e6252366da414f96cf1a4796cd59d716c842e416b3e2fe96b26dd0e69e39a5d696d0a13670c46a465de997d65cf387665ac2a8463760aff61acb03860855670604c94185fa23d215f90f1ee5f4421ba
  | 6, 3 => 0xdc013c14db824017daf47542da23181fd9ec5d2dd9518d6cd929f383d8ba77a3d7f7b97cd7735298d6e04b7ad6dc53aed6572792d64c046bd579ca03d50c53cbd3d117a3d2dbdfc6d2ad4b35d2502e8fd0fd7416d0c36bd4cdef792acdeaa29bcc7c29d1cb4886e5cafe0c58ca1aedeac91fe863c72c658fc59e75ecc5700b44c4539c56c3c051f7c3999031c354cf67c2e35fefc1a9de74c0b515ecbf94ae4dbf67a6ecbd59f062bd4cc0b8bcbd2550bc5f363ebb2aee5abaebfd49b71cf63cb5871bcfb5238496b3a8f7dab381f3c6b31a5cbfb2a3e9edb1857134b13c38caaea3e454ad33a802aa1a58f5a60b8ae6a5e5d455a5a38837a576a76fa3ff4a9c
  | 6, 4 => 0xff8168a2ff7f26a1ff3497e8fe84211afe78a72afdd207b7fd5673f3fccb9055fc9147a8fc4496c0fc34942dfba20aa8fb749747fb2b1550fb02aea3fac9d792fab0dc02fa4b37e8f9565e14f9248aaef8f83b8cf71a1797f6194ea3f5abd86bf43b0172f18240daf1098be0f0dc2aa3ef6113a7ee28bf84ec490353ea01995be9ceeface9732949e8c92918e6f491ece6374e44e59d0667e3a77b58e390e7aee3671ea8dfc8d668de1a0e0fdd36efa1dd1b0d1edceac13fdc3bea1a
  | 7, 0 => 0xe4fac21bdf9b2bafdd329d31bc640ccdbb341e12a967b5097e50c0867d6da2187c729c917a230fa478f12a1a771306257407ca1a638b81de3d56226338da78c0104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x629024060003840d82641018008410160814406c932080c0003080b2006203628044070532080da2051018180a2030001c202000000110240101800c4101428044060000000e1007101a400e2030918a4060203880c82621008280e2036800c4061003880c24641018180e203000000049103880400000003400a201
  | 1 => 0x648144068503880c0003081c10812036481c4060010440592031018000a103001902030131480c0040882304022036810a406000284058a6090180806203000000030831480e0264101b408120300192202c800880c0405101800021012881c406000000159005101a04c820340804406c130080d8a05101c24c5203
  | 2 => 0x6008180041103001022060020040c0064881800021030010a2060032040c0060881800c51036081c4068102880d9201101b04062036498a406c532080d0a64101a140a2034081c4070430480d0203101b140e203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8d0430101162808104044810220087021810508040820608080
  | 5, 0 => 0x3478e900604e0a366870b0258b993054b962a5008a2608901224078e
  | 5, 1 => 0x584159e1c4cf0154108841c714a84e0d30e4a911951888a81428081f
  | 5, 2 => 0x5e30c355cd0c04285409328cc71164c58115e0c72e06948240a05681
  | 5, 3 => 0x4c640985e90710020d5012c20b1270200b22e109815815bb62640cac
  | 5, 4 => 0x26952133285e10769c73a324950e20a48261c40c01164009a280c439
  | 5, 5 => 0x14f492e4c39299022d4332004e280820926027938e60558154a91782
  | 5, 6 => 0x564008e604608102041162656003066859c16cd9bf2a38a817c28225
  | 5, 7 => 0x6e0a2052078ba986a408120a16190430998188512f42b808e7108a0e
  | 5, 8 => 0x71c98112dc18e702178e8ca00a65f1850e425512106588088a2d52a
  | 5, 9 => 0x585d8104cbcc4b24952015eb97a65c657a4024a5496641eaa712099a
  | 5, 10 => 0xb385e6418e4ca17022e05326
  | 6, 0 => 0xa43a8af3d3532f1d417af02389d09930f269f3894e5f3672f9b30838
  | 6, 1 => 0x9d328bda0e018198f6826707a9af9e989289e380cc1c38f133cbe72f
  | 6, 2 => 0x1cbcf503341eb85e7a83d1ca282fa15094c5f4262f98f57925e4874c
  | 6, 3 => 0x7abd30ea2be89270bd3123d4c701024870e0330f1e1c0474e2138826
  | 6, 4 => 0xa8be72f074e62f4d30f38a749c2fa73aa509ae27015f39c0e9954938
  | 6, 5 => 0x9cbe812a1389cc9d326b89d3009271413011c4a78e3cf57af5152855
  | 6, 6 => 0x5ef48130345eba32066cea0bdc013c38f55a4bd4525ebd7a606be812
  | 6, 7 => 0x9c980ce264979e98bdc1e4d31c533d417925f417a60205ebd7b31e92
  | 6, 8 => 0x4c9a7507156ab8a6be92f2405eaf5e400bd9f40c814d5279e3cbd79e
  | 6, 9 => 0xe1c4e714544e4c9891932be638
  | 7, 0 => 0x70e1cbc70e1c3872f1c3872f5e3870e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 5 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 44 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 183 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 183 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 138 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (5, 4), (12, 4), (8, 40), (9, 41), (12, 28), (12, 44), (13, 29), (13, 45), (17, 16), (24, 16), (21, 20), (21, 29), (24, 28), (25, 29), (33, 32), (33, 41), (37, 36), (37, 45), (56, 40), (57, 41), (49, 48), (56, 48), (53, 52), (53, 61), (56, 60), (57, 61)]
def r1sG : List Nat := [1, 8, 5, 12, 8, 9, 12, 12, 13, 13, 17, 24, 21, 21, 24, 25, 33, 33, 37, 37, 56, 57, 49, 56, 53, 53, 56, 57]
def r2sG : List Nat := [0, 0, 4, 4, 40, 41, 28, 44, 29, 45, 16, 16, 20, 29, 28, 29, 32, 41, 36, 45, 40, 41, 48, 48, 52, 61, 60, 61]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [58502638731264]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 2
  | 5 => 29
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf1b9d4434ed6ee3f
  | 5, 0 => 0xfb7badf2faa50d48f66f8266c6597ed7c4ec6a0daf62e599aea1600ca761c25aa36e1e3d9e5e93f693134cbb90a0db9c8b84ec7a8383c93b832518837a809ad77a55d19b77638b1c73f7ea0d7220c6e0681f6d335062f3064441741443e2c35c3be1a01d382135f53544ae2132de71b910cd2224
  | 6, 0 => 0xe8865fd0c7ac3e4db9bca21d9c6afba4788d0285782e51cd702d2e8e6c6cc4666888f6dc672a002a30ead967
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc880000cc880003300330033003300cc00cc0000000003300000033000000cccc0000cccc0003322332233223322cc00cc00cc000003030303030303030
  | 0, 1 => 0xcc88cc880000000000033330000333300000000cccccccf333333333330000004400440044004622222222222222200cc00cc00cc00cf333333300000000
  | 0, 2 => 0xcccccc00cccccc00000000000003333c0ccc0ccc0ccc0cc000000033003300cccccc00cccc0003333003333330033cccccccc00cc00cc000330000003300
  | 0, 3 => 0x3333333333003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x114804188204
  | 5, 0, 0 => 0x408c0728c460354c5029cb118149560c4602a0c05414623140a8201495189e602a00a4b9460525aa818809560c0a4aa06602d4650292a811cc05
  | 5, 0, 1 => 0x33040a540cd5528cc0559503aa92a89180a53100a6ac4660295023100a33015453148052cc660295120292a6029cd5
  | 6, 0, 0 => 0x103301496c20660299881980a6020c40294083014e500cc0535408188c05030660295171980a600cc5029408181495
  | 7, 0, 0 => 0x81980a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0fc00cb0cbfacb00000cb0c800ff0fc00fffffffcb0c80030c33cc
  | 0, 1 => 0xfff000000f03ff000ffffffffc000000000b6fb72534f3405fff0000
  | 0, 2 => 0xff0fffa00003ff34f37cd000cbfaff0fc00ffffc05fff340500003fa
  | 0, 3 => 0xfffcbfa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe00e140e3ae3f0e3a02b0e00e140fc0fd40e3ae3f0e3ae3f0f0cf3cc
  | 0, 1 => 0xe3a02b003f02bf000fd4fffffff01c51c0fa2aa3201c51c0ffff02b0
  | 0, 2 => 0xffafff0000000ffcdffcf000e140ffafff0fc5fd4ffff1ebf03a02b0
  | 0, 3 => 0xfffe3f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 4 => 1
  | 5 => 50
  | 6 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcb407eaf
  | 5, 0 => 0xfdeb7a4df71871dff6b9c127f68c5e80f62dadc8f1a752f6ee2c8a89eaf833c0ea6c2061e95f0bcae822043fe5b56f84e5295c25e236a178dba2ecd4ca8abafcc96b8fbcc16a6c7dbe12207ebdaa0255b8673e19b5137d59af7648c1aeea3562ad2639dca3a158329fb4e36c9f50eb269c4440868a6e74fa894840bd88e990058538e25f8228175680e86cc67fc35f137d28029e77e53e62653667d86102976259e07bb9524699ac41cbc1cc41a6179f1e0f59af1af66afe1aa932a11a6a579f16d8fd2112045036
  | 6, 0 => 0xe3c1d732e335c3d3e054aec2dda09adcd3b21256cc9e836fc57e2f84c50133acc2be4c71c2a4578bb673a5c7b479dde1a323d1d6938a29818cff9f0a75f1a6106921a5eb66c80b75653667d8433ec291390efd9136487f012f8f293226460bbe1acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14202000e101006488080310404000c202000a1000007080001044000188200000000100030800032440001082020000003004208000000000000000504c4200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1192d69c640848162c47510c940c2121cc520c41
  | 5, 1 => 0x1518316453cc8239243116a
  | 6, 0 => 0x102421020884810502208824050840848
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_41 roots_41 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 40, 42)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (1, 3), (10, 2), (5, 4), (12, 4), (5, 7), (14, 6), (8, 40), (9, 11), (9, 41), (10, 11), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (17, 16), (24, 16), (17, 19), (26, 18), (21, 20), (21, 23), (21, 29), (24, 28), (25, 27), (25, 29), (26, 27), (26, 30), (33, 32), (33, 35), (33, 41), (42, 34), (37, 36), (37, 39), (37, 45), (42, 40), (56, 40), (57, 41), (42, 43), (42, 46), (49, 48), (56, 48), (49, 51), (58, 50), (53, 52), (53, 55), (53, 61), (56, 60), (57, 59), (57, 61), (58, 59), (58, 62)]
def r1sG : List Nat := [1, 8, 1, 10, 5, 12, 5, 14, 8, 9, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 24, 17, 26, 21, 21, 21, 24, 25, 25, 26, 26, 33, 33, 33, 42, 37, 37, 37, 42, 56, 57, 42, 42, 49, 56, 49, 58, 53, 53, 53, 56, 57, 57, 58, 58]
def r2sG : List Nat := [0, 0, 3, 2, 4, 4, 7, 6, 40, 11, 41, 11, 28, 44, 15, 29, 45, 15, 30, 46, 16, 16, 19, 18, 20, 23, 29, 28, 27, 29, 27, 30, 32, 35, 41, 34, 36, 39, 45, 40, 40, 41, 43, 46, 48, 48, 51, 50, 52, 55, 61, 60, 59, 61, 59, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [58502638731264]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 22
  | 6 => 420
  | 7 => 606
  | 8 => 162
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf38231f8e7d21421e4bdc16bd7ddf3fbd3d746a3d0569159b464fc88aec1503c9d4e9e639532af4a8ef611028c871b7b7d122fcf6eda3d525bbd010e5027132445b2e1344562c2a0264306421b5f46df19a6f3ee07ede7d1
  | 6, 0 => 0x2835c5da282d00c628003a54273892682663523b25fa3fed24979b8321a9b152216eb1d7212acd2a209fa9bc20765c63206cba9520250aef1ff2102c1fb4275d1e5704281e3282e01d6702771d43744d1c9c7eb21c13341f1a74e93d1a1cd76319b7757919504bf518da50a118a2a9a4189c252817a3e77c16863f411510404e13810b82133523f81324e9aa1253f9f3123931b211dc05fd0ffbfffe0fbfbfc00e86b6c70de6e1710db3cbac0d0cbbba0cbf84090c82feec0c66363d0c62855f0c2603140b052fcd0b000d2f0ad6a48109e5a46a08fdd22406ec702e0657cab40565a2fc054c2c5804ab5bb5044c50f702c8829f01ebc7fc017d399e0019a9c2
  | 6, 1 => 0x4c093cc14b48fb2f4af277eb4accd0644a7df5674a558fbb49ecb5b0494fc6964940913c48ec849148dc02a34881c4db47ab0a85479893a0467b4ef0462e51fb462cdca04600460745f7ea7844961f53448e9c834422c75f4418a12f44123fc443d2978842f5c25942e2380a41c8fd7240fd7d0940a7d54b3fbdb9f93f25fd303dd719173d828af53d5106293c151c9b3bd2c6a83b3a508c3af0527639bbd92538ddb53a387b52bb38564d90383ef5c9379a7acf359447173572808f3400ee5233eaeadd321d5bd43209c3cc3150cc17312de9ab309b8cdc3030855a301675302e3ad9292d4599c22c3fd7872b533c942b0d9f0b2aea23dc29f466ac28ce70c7
  | 6, 2 => 0x76e9e93b760b20f275a134667576c4be74e88858741d3a7c7366d93772887291722d602f70edc2506fd46fe16f97b1b36f7fbda26f17fc5e6daed7776a0d4c9968db5e1668c0db8367d0eb4d67bb194867b12ee365f0242d65bc40d0654707cf64836fd163e99c5763cea99f62bcab6062335cfc622fb086622a71426205b40d61f12af761ed9e3761e0a35c617825fd60a2a082608245d15f97610a5e2e4ca25d0753bd5b2f691e5af05dc15a6300f758beb60e5883ea5057c602ee57a17dee56705c5355f48d8255970e1f555af10e54f931db53e1bf8a5340e42751b94e75515ef71e51306bd250c31e474efc4d434ddec60e4dc353594cd1e61f4cad0265
  | 6, 3 => 0x9e87a3f39e6201159db8a1379d13f6189c81fb169c4875af9b7473ee9b0cb1df9aaf59b39a6688a69a188de099bd0b2a98cba35d98abfe2c966b9f829419aea4932e2c45932cfe2c92ddc5cc924822c492247bbe9217b27e91eb9e1491e25f7891ac87c890672e7e8f7d3f358e71c3148d622b388d3c39ef8c78e2518c5455898b8551708ab217bc893ca7da892d505988f3d6cd881c3b6d86e6ffce861c37dc85c0d9e2844e0b1083319e9b83156b6781aeace1808309807fe03b257f1c29d27e80d48e7e7a12177e71041a7e50a9697d443f337c77d70c7c6549117bd114c77aff20037a6675167a03061879407f31789d3bea786c39b47829c67776f1e7fb
  | 6, 4 => 0xc66b2865c5fed3c6c5fd5e6bc2c7ab7fc1f87ba7c1397415bfeb085dbec30017be6c7cd3bdf7fa4fbd66ba98bd2187f4bc9c7048bc57c0bdbc56078bbc4c1ab8bc449ad0bc160f84bbed9928bb390de7bac0d441ba346190b9f553d8b971ef60b810243bb792a617b7701ef4b67a61c4b5dbdb6fb543025ab4f8768cb4d962f6b4bbc0f2b421da33b12bba56b0fc8fddb0cb0b11b092519eaf4c8a62aea6682eae77528fae6a575eadf4acefac57ba22ac41a57eabd05278a9ecfd8fa90e4bffa85c7efba6fc3cf2a63d7091a589e809a545f5a9a537ae56a5222040a3e9fdb1a3c5c7bea3aa8a42a30c3a59a1d9e057a0d7f350a0bf9eaa9fb9dc6f9ebc5f90
  | 6, 5 => 0xed0840e9ecba8419ecba3d91ec1740d2ec017c18eb1ec402ea63ee23e9ed97c2e8006982e7dac0d6e7973f64e6e8fc0fe6930245e6364ebbe5a76517e34e74c9e2ec2995e263b4ace1e0ec26e1d334e5dfc6df3fde29ad41dd4c9cc4dcc566d3dc3ae06bdb7ae322db351e30dac55430da494e71d932fd7dd8c10cb7d88f37d9d8752833d80765b0d7fd74b9d5727fa9d534696ed466a5c6d3e83490d3c105cad31165f2d286411fd1a8518ad1934c55d12f78e9d114979bd0a8c277d0983adcd08158a5d057efc7cf89ee0ccf683322cefa1deecea96e06cd837821cc38baf6cbfdef38cba49ca0ca6bcf76c9ea613bc96e926ac9111307c7d897a9c7c04ba4
  | 6, 6 => 0xff4ba807fec5ee5afe6d518cfd73bd68fceeb038fca75541fc1daccbfc05b8bafb964055fa80ce36f9ac1b36f93adecaf7f13ecff7a36eddf6c269c6f68f704ff6874f13f51cf611f47d59d8f33f4a16f2df2004f2b7f0c6f2385600f1fad976f167db4bf0be441bf054a4b7efe56814efdf4df9eeb95814ee7924ebee77260fee669e74edfe2115ed7362b0ed36cc35
  | 7, 0 => 0x18917f94184d3c3617e17fa4173fcca617330ef716e93f8616b5a5a31688a7821674e95d15e3d4b9154ef3781517f78b143aa3a713c64d7e138eec7e12c08b431205328f108dfb000fcf05c80f8a923d0f7d0cdf0f4f24830f03289a0efcff2f0eb3ce750e9b16d60de050250db9ad4e0da2053a0d4e55230d4b6ee40c6465da0c1b94cd0bd7b45a0b9db11b0b052fcd0ac3454b0a9cd3050a5c89780a4b0a760a17f4570a01adfb093426e008c58736085cc24607cb813406a471e5068efc2406858b010672c3e8063ab42b0637d6560634db1905aa94bf04ef3f9104a65b0d046f348303c4280903b1e82a0335143e02d3625401f73c8901dd076b0188bf72
  | 7, 1 => 0x389f11703820348c36f03f653675237c363e5dbd35ccf2f8353ffe893501728f34570b1a32fbd1a1328aacd03122624030c08bd62fbbd2e12ef501342e7ade792e1add622e12e0fb2d4599c22c7696b32aca669f2a97eee72a71ab6e2a71985b29a617f2297676152959a0af292d555f285367de285080302849b12e27fe120a2794709c273c4f3c2730f4cd267759e525a5bd032565128124c4815c24831ff624033eb123e1233a22b0f35f226564232118d8ca202b40b21fc5a0211fa9b9161f90ec081ec106fc1e1b2e8b1de210981dcd076e1daa88951d1a31a91cb541a71ca711891c35b3981baf7f6c19f7a8a219b7757919763e0f196939d218b1b33e
  | 7, 2 => 0x4d21e0a34cad02654cacc4fc4c9756d04c1c1e684bfbeabe4bf51ad84be144934b7f91094b5b13894b59e9114b3060ba4af277eb4ae809a44881c4db478a6e5d476239784697f60b461814c645fd5e5945e0043845cc75a2453f38bf44d9b186448e9c8343f8662a43f299ad43d95130433fa33f42e4851042e2380a42cb687441eec1fc417c5d42417ae7e74171117d40a152fa409f91b9408d4406405648193fe1dd833fbdbece3f9fabee3f25e83c3ebf5c103e3f28e83e209aba3d43831d3d249fa53d10b9f73cf1100f3ce2df743bf742e43bf0696a3b3a508c3aca73853aa0f6463a8e31643a53efb239f21f0339bb472c3947e50c393c29eb38de45a8
  | 7, 3 => 0x6c55ce416c3bcd976abab8cc6a6b8ad869c6928369a8c8e769548d2468c3f13e68c0db83688c5c726722c01366ae51336608c413653c54e463cbc1f16338ce3862d8cb5d62b0a6076262777d617fd3bf613ba4ef60b0d11d5fc132ed5f4dc09b5ef7b5895e86d97f5e6df5515e053f7f5d05a0265cc01deb5b54c5be5b212d615a9e49cd5a51fc5d58bd7e385883ea50587751ae5842b2e65822534a577e2815574a3c07571648a4570a8d8356d70a4956662e7d565e118d5551815c54f26f8a545cd279540cc155533d603a528536645270ec6c50ca35394f968dac4f700cec4f5a6fd74f3f04dc4f22f2e64f09552f4ed591294e8eef6e4e7a72fa4e2e2ce8
  | 7, 4 => 0x8687ba56865f7def864345b3862eae4f860c2be686085821847b5ba084439cc98394a9d48342e1458304972582f72c4482f711c782c9e5be81aeace1816d22cc813e17868119fa02802347c37eb184a27e9f37be7e9acbe47e7f34b57c3f8c1e7bec30057bd6da417bd6c72e7b3657e27ad104f37acca4a27aba2e2f78ebe05e78968c467888ea1c7887bc0378205ff5764ca3347645b546760b20f275714171753745407440dbf173e4978d72d87a3472c5acef727e079d723ff34271f64f5d71d3a0287162bd457155f4057084376f700f7e0370065eca6fa9bfe86f987e2f6f29ed786e9f0d0f6e3412e76e09f0ed6df1abd96d3e70846d074e006c95637b
  | 7, 5 => 0x9fffb3829ff98a179ff09b9b9fc06a3d9fb9dc6f9f6457389e99c5e79e11f3cf9debb0569d0c31949cebfdea9c87a5cf9c2b33e99c0635639ba8ca2e9b5a16b299b00c5c997c980a996c106f9897bb259863be11985daf7297fd24de97aa230d96d72ef996574db4962c214794e879569419aea4940b25729400e2b09350940a933fa5099323bdfe919e460b91753aa991248d7d90f1fd3290bd793590211671900c104f8f0596a88ef1cae28ed3aa658ec5f6a58ead3fb68e6302838e46ca478e0fce5a8d7aed198bc7411e8ad5b1988acc513a8a6e29a68a312c308a02ac6a89a6aaae8944bb8888e7509e888a453687faff6987f4d5fe87772c7f86ac5f4f
  | 7, 6 => 0xbb047345ba98dc13b9776341b94d0b18b93a9098b88ab25bb792a617b72f4b60b645a547b62c130ab5fc712db5df9bc7b5dc167cb56f7cbeb5627960b556e661b4840d22b41b57e2b4042bddb3c24a54b2ba2b05b2a00218b29fed24b28b9fb9b14a7c74b0c810ccb09ea48db05ce45cae44786dae08364cadcdf49aad4fc582ad4fb26facb62ed3aaa11690aa530286aa396a82a9b862a5a9775949a946f7e0a93b3cbfa8792f63a82101fba7d11002a7ba6418a79c234da78974f5a73369e3a6a6d81aa675d689a63d7091a5ef34eaa50189bfa47ecfbfa3b90a0fa3aa8a42a335d7c9a31d2404a2fae475a235e5eea17ec228a14856ffa0bf9eaaa07e6740
  | 7, 7 => 0xd69eb6ddd6827ea1d636b048d53a0bd0d5220327d425abe6d3d3e2c2d25270bad23889ebd2310868d07fa50ed05f4c48d040213bd033f968cf8adf10cf89ee0cced1b316ce6a62a9cdaa44eccd258cd1ccdc4331ccadb7e5cc67d89bcbfdef38cbf15696cbaa415bcb9c5832cb5012d4ca84926bca510f31ca08f644c9ea613bc8766482c85246a6c82a4e78c786c63dc73cb660c6c77440c6c14ad5c64792fbc5cde024c50fba8ac4aa3351c47ed87dc4443a21c427e45fc36f2174c3140345c2e577f9c20f561cc1a1f633c1876da7c127e76fc0c3705dc0115bb8bff61aa3bf6f1fc0be6c7cd3be620e8cbe4929dbbdfeffd1bd4686eebcc92f26bb4425ea
  | 7, 8 => 0xf3fd0e68f3e1749ef2962ebaf1cfaefdf1923b7af180c0ebf1249f18f100029ef0b3b5a4ee396f22ee2ae944ee05fc0dedfada7ded36cc35ed105b43ec65e546ec01c0ebeb874b40eaf3f069ea8b3a97ea00f266e9bfba2ee9840b59e899e251e887fcf0e7dac0d6e6e4ee01e6d7f775e5705445e50cd6afe46a920ae39c43bce34e74c9e27b5cc0e26d9beee16bb0c1e0b7f111e0a57a9ee08152e8e017b384df0b317cdef54073de90a8c9de3a34dcde34bdb4de2e2f83de29ad41dde58fc0dd2587bbdd22cdcfdc3ae06bdbf60804dba8edfedb14ea86da753f05d9a7dbbbd982c8fbd8df48fdd8673fabd7e10ea1d779ba3cd745c6d9d71e836ad6e1b064
  | 7, 9 => 0xff0402b5fe82066dfe559d87fe4fb680fe2c1ca4fde82e8efcbec070fcbd4b15fbc1bc8dfbbcb1d0fb98a968fb964055faf13167fac83e9afa99b34efa01bf3ef9c46b9cf98630cef95b18eaf91b5e93f9008fb6f8dbc959f8c1c8aff72f125df671312cf528b1c9f517e2e5f4b81c6ef488d54ef467878c
  | 8, 0 => 0x61b3740a61318505608a602b604bbc7e5bfedc645883ea5053fb90b353ebb6ee5391b86c538ed0be509f8ca34def43ed482cc71147e5621746cd9c5043cfd0224303f2f4408d4406405648194027bccd3eca17bc3bcc4b8e3a4179283a3b4fbd3889bf7235db239335895b04352b3a59327c9e7a31c32ec3317904b92f1583e82d7c3bfb2cc710002c8995d12aa950482900b4f724c4815c248349f2241a19e722b3913a214b27411e1b1b781db36f6a1d3ebfa81b9b06e3196939d218ed5c0817c0281514c25be713c64d7e106602d20f88aeee0ed133ec0a5133e107a3890607852a5a06533b1404be9b5d0327c545020fff7e01dd076b01c0cf2f0185e19d
  | 8, 1 => 0xcacb121cc9d81675c82a4e78c7fd48dcc638f60bc2d474bfc2157f87c1959e42c026c9e4bf75efa6bef995f1bebd2cbbbe620e8cbcc844cbbbfbc9c3bb5f66ffba11faf3b8b93da7b800f691b6b375dab60aa1c8b14a7c74b0bd8805afabcd08ae08364ca7787976a5ef21d7a4c9dd97a3c73aaaa1f4e3619deb9d439bca8518991cda3d9790a9e095f962649492ddb290943691907613238ea1b5b78c0b847c895dd9a188c8f86087b4a88f861b4d85861a5c81857f3777836cb1a683490ab0801c3ae380067e947d57e2b57a98c0657a076bf279ff8fe979cd3ffc773a3b4c76e1ad9c71cfa26f6f36b6b86e04382c6c8cdfa26608c41363e033f763e020e4
  | 8, 2 => 0xff123350fd76da79fbcfa734fac83e9af9a8b337f87f3071f6b22f67f528b1c9f46969daef6634edece046c1ec01c0ebe9877a69e884d77ce6527f1ce5856fa9e183f5d5e07b3ab3df5c7d15dc06615adab6ff36d982c8fbd4b5a9d7d35f5289d2c7c583d271ba71d1c37e0ed03a22d3cddc3d11cd79adfbcbfdef38cbbcb7cecaf82cfdcad7f953
  | 9, 0 => 0xf61649e1ee12c54deab44034c708d5a6ba47a138b749d50ab40748eeb158ad0f8302b3d66e4243825d017f514e31041e46d957713e51fe3b3ba45360358f846f196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0055ffff0055ccccccccccccccccaa55aa55aa55aa55ffff0000ffff0000ff00ff0000ff00fff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa3333333333333333
  | 0, 1 => 0xf0fff0fff0fff0ff88aa88aa88aa88aaccddccddccddccddaaaaaaaa5555555500ff00ff00ff00ffffff00ffffff00ff00ff00ff00ffffffffffffff00000000
  | 0, 2 => 0xffffffff00550055f0f0f0f0f0fff0ffff000000ff00ff00ff00ff00ff0000005555555555555555ffaaffaa0000000000000000ffffffffffffffff00ff00ff
  | 0, 3 => 0xaa00aa00aa00aacc88cc88cc88cc8800000000ffaaffaaff00ff00ff00ff00ccccccccddddddddff00ff0000000000ffff0000ffff00fff0f5f0f5f0f5f0f5
  | 0, 4 => 0xffff00aaffff00aaf0fff0fff0f0f0f0f0fff0fff0faf0fa00000000ff00ff00ffffffffff00ff003333333333223322ccffccffccffccffa8aaa8aaa8aaa8aa
  | 0, 5 => 0xaaaaaaaa88aa88aaaaaaaaaabbaabbaa3322332233223322ffaaffaaffaaffaaaa00aa00aa00aa00ffffccffffff0000ffff00ffffff0000ff33ff3300330033
  | 0, 6 => 0xffffffff00330033000000000000ff0000ff00ff0000000000cc00ccffccffcc0055005500550055ffff0033ffff0033ffff0000ffff0055f0faf0faf0faf0fa
  | 0, 7 => 0xffff0055ffff00ffffffffffffaaffaaff00ff00aa00aa00ffffffffaaaaaaaaaaaaaaaa0000000000ff00ffffffffffcccccccc88cc88cc00aa00aaffaaffaa
  | 0, 8 => 0xff00ff00f000f000aaffaaffaaffaaffffccffccffccffcc0000000055555555ffffffffffff00fff0f1f0f1f0f1f0f14455445544554455ffcc00ccffcc00cc
  | 0, 9 => 0xcccccccc88888888f0f0f0f0f0f5f0f5ffaa00aaffaa00aaffffaaffffffaaffaaaa00aaaaaa00aaaaaa88aaaaaa88aaffffffff001100110000000000ff00ff
  | 0, 10 => 0xfafffafffafffaffa0aaa0aaa0aaa0aaffff00ff0000000000000000ffeeffeeffccffcc00000000ffffffffaaaa00aaffffffff00aa00aa00ff00ff00cc00cc
  | 0, 11 => 0xffffffffaaffaaffaaaaaaaa00aa00aaff00aa00ff00aa00aaaaaaaaaa00aa00aaaaaaaaffaaffaa00000000aaaaaaaafffffffff0fff0fff0fff0ff00000000
  | 0, 12 => 0xff55ff550055005500ff00ff00aa00aa0000ff550000ff550f000f000f0f0f0fffffccffffffccffffaaffaa00aa00aaccccccccddccddccffffffffffff0055
  | 0, 13 => 0xf0aaf0aaf0aaf0aa333333332222222200550055fffffffff0f3f0f3f0f3f0f3ffff00ffffff00aaffff0000ffff0033cccccccccc88cc88ffff00ffffffffff
  | 0, 14 => 0xffff0011ffff0011ffffffffffff00aaffccffcc00cc00cc00330033ffffffffffeeffee00000000fffff0ffffff0000ff00ff00cc00cc00cc88cc8888888888
  | 0, 15 => 0xaa00aa00ccccccccccddccddffff00ffff0000000f050f050f050f0500aa00aaffffffffffff00ffffff00cc00000000ffccffcc3322332222222222
  | 1, 0 => 0xf0fff0fff0fcf0fcffffffffffff0033f0f0f0f0f0f3f0f3f0fff0fff000f000fa00fa00fa00fa00ff00ff00ffaaffaaf0f5f0f5f0fff0ff0000ff000000ffff
  | 1, 1 => 0x5500550055005500ccccccccccffccffffeeffeeeeeeeeee0033003300330033ffccffcccccccccc00000000ff55ff55ff00cc00ff00cc00ccddccdddddddddd
  | 1, 2 => 0xeeeeeeeeeeeeeeeeffffffffffeeffee0055005500ff00ffeeffeeffeeffeeffffffffff550055005555555555005500ffaaffaaeeaaeeaaffaaffaaaaaaaaaa
  | 1, 3 => 0xaaffaaff00ff00ff0000000033333333ffeeffeeffeeffeeffffffffccccccccccffccff00000000fcfffcfffcfffcffffffffffaa00aa00aabbaabbaabbaabb
  | 1, 4 => 0xccccccccffccffcc0055005555555555ffccffccaa88aa88ffffffffffccffcc55005500000000000000000000330033ffffffffccffccff0000000055ff55ff
  | 1, 5 => 0x5555555500000000aaffaaffaaaaaaaaaaffaaff00000000aaaaaaaaaaffaaffff55ff55ff00ff000000000011111111ccffccffccccccccffffffffeeeeeeee
  | 1, 6 => 0xffccffcceecceecc0011001100110011000000003300330000ff00ff55ff55ffff00ff00ff55ff55ff00ff00ee00ee0000000000005500550000000055005500
  | 1, 7 => 0xffaaffaaff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x19140206015080418060551704020605504031606015040302061350a140f060150a1502060150a140206135041202060550402060511510040f060e50804020d0550402060c0b50a0206010950807020605504030201005
  | 5, 0, 1 => 0x80a0f060e50a1402010051903020601507140206015041c021b0c5041a0206055
  | 6, 0, 0 => 0x10041c0f010060a1a0206010b608040f13000b6080a021e010b60a121c0206016270206010b11610042606010b608041c25060160a1c02060124608071c0201006230403020601608041c0201226080a0f210601608041c0f0620610040f06011f6041c021e011d6
  | 6, 0, 1 => 0x1004020613356041c020601346170402062b336321c1a020601608311c0206016041c1a300601617041c0206136080402062f0b610041c02060e608041c02062e6230a1a0206016041c02012d11608072c02062b6082a0206010b608290f06010b604281c0206016
  | 6, 0, 2 => 0x17041c1806016043006010b116080a1c3006016041a0213000b610040f06012b608040239010b6041c02060138637321c020601610041c020100608041c160613608070206130b604121c02012d6191c020601116041c0213002460a1c020601366080402012d0b6
  | 6, 0, 3 => 0x80a1c2606016041c021b0111623191a020601608400206010b6083f1c02060163e043d02063b6080418062b33608041c020d2b608041c180613610042c02062b608190206010b608040206053363c041c021b3b6042c02062b3a623041a021300610040f06130b6
  | 6, 0, 4 => 0x8040f06461f6080a450f06016041c02060c44608071c020d01610040f0601356041c02060e1160804021b010b6430a1c0206136041c0f010011610040206130b6040206133a0b608041c420601608040f060e0b608041c0206416100a1c0201006080a0213000b6
  | 6, 0, 5 => 0x41a160601486100a0206130b6041a02060e0b6071c02060111608041c4e0601617041c0206016041a0f01000b6084d0206010b6084c02064b0b608042c020d2b6080a02064a0b649041c0206016041a020613486430a0201000b6041c1a0f061360804470f06016
  | 6, 0, 6 => 0x41a02062b33604531c0f06016520a0206010b60804020d130b608041c160601608041c0f4f01608070206010b651041c0f06016100402060150610041a0206136041c020100246040f06130b116080a1c0f061361004024f010b617041c021e0160402063b0b446
  | 6, 0, 7 => 0xa1c02010011659045806010b610040f06010b637041c020613608045706560b6042c02062b246040f06013a0b6041c0201001d6041c1a160601643551c0206016080a02060e0b6041a0201000b607121c0206016041c020601546080a0f01000b6041a0206461f6
  | 6, 0, 8 => 0x40206130b2465f0402065e0b6041606010b1160a1c14020601610040f2106016080a5d02060160a1c1a0206136080a0206461f6041c1a180601608041c181e016042c02062b1d6100a0206013563e041a02065c6430a1c0f06016041c02065b5a608041c1806016
  | 6, 0, 9 => 0x80a1c024f01608040601640b6510a1c020601643631c020601610041a0f0601608041c0f1e0160a0206130b11604620206010b61004021e010b6100a0f06010b604120206130b610271c02060160a1a0201000b610040206010b608041c026101660071c0206016
  | 6, 0, 10 => 0x8191c0206136100a0206010b6041c020d011160a0206013a0b608290201000b608040269010b63c041c02060c63c040f063b0b6680a0206010b604671c02060160a531c020601604024f010b11608291c020613610040206016663c0402065e0b6080206010b656
  | 6, 0, 11 => 0x8270f06010b637041c020601643191c0206016041c030206016042c02062b6d6040f06010b24604121c020d016041c6c0601116100402062f0b60a1c1a0f060160804020d010b610041c3006016086b1c020601608191c1606016086a1c02060160403020601486
  | 6, 0, 12 => 0x10040239010b608041c0f13006100a1a0206016080a1c021e0160a0f06010b116271c02060111610290206010b608040270010b610040213000b610041c260601608046f06010b608042606130b604120f06010b608041c021b13608041c020d466041c1a02016e6
  | 6, 0, 13 => 0x40206010b7460412021e010b617071c0206016271a0206010b617041c0201006040206010b1d608041c020605604730206010b608720f06010b61004450f0601610047102060163c0a02063b0b6040206010b246041a0270010b608291c0f0601604021e010b116
  | 6, 0, 14 => 0x10041c0f0613610043d020601608042506010b608041c1601006321c02060111608321c6c060160a0206010b24604750206010b6041c30060111617042c02062b6080702062b33608040f06200b6191a020601486041c1a02012d6100402010035608071c0206136
  | 6, 0, 15 => 0x8041c0f060e6041a3006010b608042c0206056040213000b11617040206130b6080a1c021300676270206010b6100402060e0b608071c180601608041c1801006000a14020601500041c02060c5191c1a020601610040f01000b60a120206010b608191c0206016
  | 6, 1, 0 => 0x41c1a021b01610041c160601610040201000b6041c1a0201786087a0206010b6040201003a0b6190206010b11610040206461f6040206010b79608041c021b0160a0206010b36608042c18062b608041c020178610041c0206136041c0206133a608771c0206016
  | 6, 1, 1 => 0x80a2606010b610041c024f01608042c0f062b6100a1c0206136041c1a02060e6041a020100486080a0f06011f6080406017c0b6040206010b7b6041c1a0f0100608041806130b6084c1c02064b6040206010b6d6080a1c02064a6080a3006010b6430a1c0201006
  | 6, 1, 2 => 0x71c1a020601608071c021e01610041a02010060804020d2b336040f01000b1160004030206015080a1c0f01006520a1c020601608041c020d13608071c020601608040206410b6100a0201000b6087d0206010b6041c0f061311617041c020d01604530206130b6
  | 6, 1, 3 => 0x8041c180d016040206461f1160402062b3311608041c6c06136041a0f06130b63e041202062b6041c02065b7f659041c580601610041c0f0601608041c5706566041c0f06013a60402060e0b116430a0206130b6043d020601246080a1c02060e608041c027e016
  | 6, 1, 4 => 0x10041c021e016041c0206131d6041a0206130b6040201000b246080a2c02062b6100a1c0f06016080a0f06130b60a1c1a020100610041c02060160008040206055080a0f06012b6041c0206132465f041c02065e6041c160601116080206010b80617040206010b6
  | 6, 1, 5 => 0x23041a160601604531c6c06016680a1c020601643550206010b608041c8106016430a14020601604120201000b6041c0206137460a1c02061311604530f06010b604621c0206016041202062b336041c18060111608041606010b608040f4f010b651040f06010b6
  | 6, 1, 6 => 0x41a024f010b608321c02061360a140206010b608191c02010060a1a0206130b651040206010b6041c024f0124604121c1806016100a1c0206016042c1a02065c60a1c0206013a60482020601246430a0f06010b608041806010b63c041c0f063b60a0201000b116
  | 6, 1, 7 => 0x8040f1e010b608041c2606136041c021b3b44604121c0f06016041c02061379686321c020601608271c0f0601608041c8506016041c1a020d016430a0206010b6041c0f060124610270206010b608048406010b60804830f0601610041c02062f608041c020d016
  | 6, 1, 8 => 0x80a140206016041c1a6c0601608042601000b610041c023901608048706010b60a1c0f06011160a530206010b623041a0f0601610291c020601608290206130b610041c0213006080a024f010b6510a0206010b643630206010b6041c0213003a6041a0f06010b6
  | 6, 1, 9 => 0x41c021b13116271c1a020601610043006010b6086b0206010b6041c0206011d637041c6c06016041c021e0124608721c0f06016041c1a028801632531c0206016041c02016e1163c0a1c02063b610191c0206016080a890206016041c0206136d608041c0288016
  | 6, 1, 10 => 0x41a021e010b6080402016e0b6040206010b8a60a1a0f06010b6
  | 7, 0, 0 => 0x8042c02062b0b723041c1a0201007048b1c1a020613704452c1a020601710041c0f06010b708048d1c020601708041c0f0601567080a0206010b1f73e08041c02065c7041c1a0201000b708042c0206018c73e08042c02062b708042c3d020601708040f06012b0b708041c02060144708048b1c0206137
  | 7, 0, 1 => 0x8041c02010033708041c0f06011370804911c0206017000a1a0206010b6041c020601247f7041c0206130b117048d1c1a02060170804901c0206137042c121c02062b7041c0206138f1172308042c02062b75908040f06010b71004020601130b73c041c02010011708041c028e06017041c1a020601447
  | 7, 0, 2 => 0x8040206138f0b700041c0213001163c08040201000b7084c0a0206010b70804029406010b7080a1c0201000b73c041c1a020613704901c1a02061379308041c0206137041c0206012b247042c1c02010011708041c0206019270008321c020601617042c1c020601723041c02061311708071c020601337
  | 7, 0, 3 => 0x8040213000b65f10040206010b79608041c020601700041c0206017961008041c0f0601723041a0206012b708041c02060195708040f06010b3572310041c020601708042c0201000b72308040206130b7042c1c1a0206137041a0206012b0b710041c0206010b708042c02062b337041c0206013a0b7
  | 7, 0, 4 => 0x41c0206015c11708042c1c1806017041c1a0206014873e08041c026901710041c0221060170804450221010b7040206010b115a710041c0297060170804022106130b708042c1a02062b7041c029706013a70008290206010b60010041c0201006042c121c020100708041c02060148700041c0201003a6
  | 7, 0, 5 => 0x8040206015c0b708041c0246010070804121c020613799041c02060111704532c1c020601708041c0206980171008041c02060173c10040206010b7100a1c0206010b72308041c026901708041c0206132473c041c1a024f01708040201000b117041c02010011247080a0206012b0b708040206130b337
  | 7, 0, 6 => 0x3c041c02063b0b708042c1c0f060170010040206130b610040206015e0b73e3c041c02063b710042c0206010b7040206010b1148704020601130b117080a1c02060113710041c1a02060175f08041c020601708040206010b5070004531c020613608041a0206130b7041c0f06010b1173c08041c0f06017
  | 7, 0, 7 => 0x80402060e0b608041c020d013375108040206010b79c041c1a02061370008040f01000b610040206010b117041c0206018f11710080a1c0206017080a0206010b3572308040f06010b73e041c0206011170804029b06010b70008041c0f0613608049a0f06010b723041a0206015c79908040206010b7
  | 7, 0, 8 => 0x10040206013b0b73c041c0206019e7041c0206010b24710040206010b24708041c021b0144710041c0206460170017041c02060160804020646130b7049d531c02060173e08040206010b708040f2106010b79308041c020601708041c3d020100708041c0f060111708040f9706010b70804530206010b7
  | 7, 0, 9 => 0x3e23041a02060170008040206461f600080402062b33604121c0206010b743080a0206010b708041c0f06013b72308040206010b7042c1c1a0206017041c0221060111708271c0206010b723041c020601247080402069f010b70010040206013563c08041c02016e73e04121c020601708040206018f0b7
  | 7, 0, 10 => 0x4121c02010063c040206010b1170a1c0206010b11708041a0f06010b7041c029706012473c080a1c020601723041a0206010b7042c1c1a021e0170008041c160601604451c02061311708191c020601487a110041c020601700042c02062b116041c0206013311700041c02010024608041c020601a07
  | 7, 0, 11 => 0x1004451c02060170008041c1806016042c0206010b117041a022106010b704451c0206013a70804450206130b79c10040206010b7080a2c1c0206017041a029706010b708041c570f0601708041c020601a270023041a02010060010040f06010b608040206010b33700041a0201000b608040206010b667
  | 7, 0, 12 => 0x8041c0206011d700080a0201000b608041c02064633708041c0f580601708041c020613a3723080a0206010b708041c0201004479c08041c0f0601700040206130b1163c041c71020601708041c02970646708041c021b0601700042c1202062b600080a1c020613604121c02060133723041a029706017
  | 7, 0, 13 => 0x8042c1c02012d708041c0f06011f70804a51c02060170010040206010b608040f0646010b7042c120206010b7080a022106010b700040206013a0b6a4041c020601117080a1c020601117080a029706010b710040206010b1f700041c1a024f01608040206010b9e7049d1c1a020601708041c3006010b7
  | 7, 0, 14 => 0x41a020601486041c02065b0111708041c02a70601710041c0201000b70445530206010b700041c1a0f0601608041c2606010b7a408040206010b7040206010b1124708041c020601a67080a1c0206013b7041c0206460111708042c0206460b79c3c040206010b700430a1c0206016041c02061311447
  | 7, 0, 15 => 0x8041c02061335700080a1c0f06016041a020646010b7080a550206010b7041c02065b012470804450f06010b708041c0213001173c041c3d02063b700100a0206010b60804710206010b708041c020100487a423041a02060170804020646010b7a8041c1a0206017080a1a0206010b7041c1a020601a67
  | 7, 1, 0 => 0x8040201000b357041c0206018c11708041c6c06018c7041c3d02060111708040221064601708041c0206017973c08041c021b01708041c020601aa70804451c6c06017080402a906010b70010041a02060169c040206010b117a108040206010b79c080a1c020601700040f06010b116041c1a0206011f7
  | 7, 1, 1 => 0x4901c1a02062b708041c0f06130b708043d0206010b7080a1c0206011f704451c020601247080a020646010b70037041c020601608041c0f06012b73e08043d02060170804ab1c02061370804901c02062b7003c0402063b0b600041c1a021e0161008041c02010070008041c02016e610040206012b0b7
  | 7, 1, 2 => 0x80a0206014b0b70804531c020613704451c020601747042c1c1a02062b73c041c02063b4472304451a0206017000a1c1a02060165908041c0f0601704451a0206010b710041c02060148710041c0206011372308043d0206017041c020601133a70445121c02060170473451c0206017040206010b1f117
  | 7, 1, 3 => 0x10040206010b357041c0206011144723041c0201001170004120206010b61008040206130b704452c0206011170008270206010b6080445020601337041c0201000b1170804901c0201007084c0a1c020601708630a0206010b708041c0294060173e08041c020613700040206010b24608041c0206ac017
  | 7, 1, 4 => 0x42c1c1a020100723041c1a02061375f10041c0206017000a0206010b116041c1a0206130b708040221060e0b7041c1a0206138f708041c0f060135708072c1c020601708040206460b1f708040206ad010b70008041c02012d63c041c1a020100704901c1a0201007080a450206010b79c041c3d0206017
  | 7, 1, 5 => 0x80a1c0206012b708041c02061333704452c12020601708040f0601560b70804451c022101708321c0206018c700041c1a021300608041c02210613717041c0206013372308041c160601704821c0206011173c041c0206131170832451c020601708041c020d0601708040206010b4472308040201000b7
  | 7, 1, 6 => 0x8043006010b608041c024f010b751041c0206010b708040206010b5a704451c02060179708040f0601130b73c10041c0206017041c020601245a73c08040206130b7080a1c0206130b73e08041c024f017042c1c0206131170008191c0206016040206012b0b1171708041c020601708041c0221018c7
  | 7, 1, 7 => 0x3c048b1c0206017048b901c020601710041c0206015e7041c1a0206015c700041c0206133a608044502064601708041c0206139e710042c1c0206017041c02060111487042c1c0206013a708042c0206130b79c041c0206014472308041c024f01708042c02062b11708041c02010024704531c0206010b7
  | 7, 1, 8 => 0x99041c1a02060172308041c0f060170010040201000b608040206010b487041c020601132470008042606010b61008040f06010b70008041c021b01608041c9a0f06017430a1c0206010b72310040206010b73c041c024f0111708041c18060133708041a0201000b70010041c0206136042c121c0206137
  | 7, 1, 9 => 0x23041a02060113708041c0f9706017041a020601130b71004022106010b73c0804024f010b70008041c0f010060445531c020613710041c0206011171004029706010b7041c1a0f06010b708040206130b117080a1c02060135708042c1c02068f708042c1202062b7a408041c0206137041c02061311247
  | 7, 1, 10 => 0x3c08040f06010b743080a1c0206017080a1c0f06010b70804024601000b73e041c1a020601700041c02063b44608041c02069f0173e08041c021e0171008040206010b708041c71020613710041c0206013b710041c02060124708041c0206461373e08041c020601708041c0f210601723041a020601487
  | 7, 1, 11 => 0x8041c02060166708042c0f06010b708041c1a0f0601708048b0206010b708041c020601b072308041c021e0170008071c02060160804020613af0b79c041c020613117080a020601130b710041a0206010b75f08040206010b708041c021e010b7041c1a0206018f708042c1c020d01708040206ae010b7
  | 7, 1, 12 => 0x8041c021e013370804900206010b708041c0206138c710080a0206010b73c041c02060124708041c3d0206137041c1a02210601704901c1a02700179c10041c02060170010041c0f0601608041c0206013379c08040206130b7048b1a0206010b70008040f06130b6a404531c02060170804901c0270017
  | 7, 1, 13 => 0x1004020646010b700040201000b11608042c0206010b700080a1c0201006042c1c0206012473c041a0206010b704901a0206010b70a1c1a0206010b708040f06010b11723040206010b117042c1c021e0111708041c020601b1723080a1c020601704451c1a020613700042c1a02062b6041c1a020601337
  | 7, 1, 14 => 0x3708041c02060170004121c0206136042c1c0206011d708040f06013b0b7042c1a0206010b708042c021e010b704022106010b1170010041c020601608041c0f064601704732c1c0206017080a1c02210601704029706010b117080a1c02970601710041c0206011f708040206015e0b700041c020613246
  | 7, 1, 15 => 0x8041c0206134472308041c021300700041c024f0111608291c0206010b7049d1c02060111708041c3d024f01708041c0213000b73c080a0206010b70023041a020613608042c02210601708042c1c0206467a110040206010b7042c121c021e0179c04901c020601723042c1a020601700041a0206130b6
  | 7, 2, 0 => 0x8049d0206010b70804451c0f0601700100a1c02060169c08040f06010b70804029706460b700080a0206130b608040206010b2471004450206010b708041c020646017041c020601111d7080a2c0206010b70804570f06010b7a4041c1a0206017080a1c1a020601708041cb2020601704531c0206018c7
  | 7, 2, 1 => 0x8041c020d01608041c0206139270804020601af0b7a108041c0206017049d121c0206017049d731c020601700041c0f06011160004530206010b608040f5806010b70804120206010b72308191c0206017000804024f010b6041c1a02064601708041c02065b0170051040206010b6080a551c0206017
  | 7, 2, 2 => 0x8041c3d02060170445532c0206017080a0206013b0b704020646010b11708041c024f01447080a1c02064601708041c1a02130079c041c02060124710041c0206130b700430a0206010b6041c02a7060111708040f06010b1f710041c0206012b7a8041c020601117041c0206012b3a7080a0206010b117
  | 7, 2, 3 => 0x41c1a027001608041c02060e0b700041c021e01116042c1c0206016d7041c1a0206018c708041c0f01000b708041c020601b470804b31c0206017041c3d1a02060179c041a0206010b708041c0206134870008041c6c06016041c02a7060124700041a0f06010b6a808040206010b7041c0206011f117
  | 7, 2, 4 => 0x804021e010b610041c0206013579c080a0206010b71008041c020613737041c0206018c7041a0206010b1f708041c020601b6708040206130b35700080a0f06010b63704451c020601708630a1c020601700041c02060124608041c020601b57080a1c0206014b7041c0206011179708041c160601487
  | 7, 2, 5 => 0x1008040201000b7042c1c02062b1170804b80206010b7000a1c0206011160004121c021e01608041c0221060e708041c0206461f708041c02062b3373e08041c020100704450206010b1170804b71c020601700041c0206011d6080a451c020601700041a0206010b6
  | 8, 0, 0 => 0x8041c1a0297060180008041c1a02010070010041c0206010b70008042c1c02061370008040206012b0b708041c1a0206010b8003c08041c02061373c08042c1c020601800041c0206012b1170000080a0206010b62308041c02970601808041c022106010b808041c029706010b80008041c020601447002308041c0201007000804452c0206017
  | 8, 0, 1 => 0x80445531c02060180008048b1c0206017a83c08041c02060180008041c020613af79c3c08041c0206018001008041c020601708042c121c02060180008040206010b35708049d2c1c020601808041c020646010b800041c1a020601137003c08041c024f017a42308041c02060180008041c0206131170008041c02060148708042c1c020601118
  | 8, 0, 2 => 0x41c1a0206136002308040206010b700042c1c1a02060170008042c1c021e01700041c029706011170000041c020100116003c041c1a02060170004901c1a02060170023041c02060111700041c0206010b117000804901c0206017230804451c02060180804451c0206010b8009c08041c020613700048b1c1a02060179c08042c1c0206018
  | 8, 0, 3 => 0x9c041c1a020601708041c020601130b800a808041c020601708041c0206012b118000008041c0f06016000010040206010b6a89c08041c0206018a40804451c0206018000004531c02060160008041a0206010b70008049d1c02060170008041c0206012470804451c1a0206018000804022106010b7000804029706010b7000008040201000b6
  | 8, 0, 4 => 0x3e08042c1c0206018233c08041c02060183c08041c0206010b80000040206010b1163e3c08041c02060180008042c1c02062b70000080a1c0206016000804450206010b708041c1a020601138000804b81c02060170004451c0206011170804451c0206018c81008041c0206010b8000804020646010b72308041c0206014882308041c020601138
  | 8, 0, 5 => 0x8042c1c1a020601808041c0297060111808041c0206013b0b80008041c02010011700041c020601115a708042c1c02060133808041c0206010b118000008041c02130060008042c1c0201007002308041c020613700041c1a0206012b72308042c1c02060180008041c0206130b70008041c0206138f708042c1c0206010b8003c08041c0201007
  | 8, 0, 6 => 0x3c041c0206011170023041c1a02060173c08041c3d02060183c0804451c020601800041c1a0206010b7001008040206010b70008041c0206018f708041c0206010b1f8003e08041c0206017239c08041c0206018000804020601130b79c08041c0206010b80008041c0f06010b7009908041c020601700041c020601131170008041c1a0206137
  | 8, 0, 7 => 0x8041c0206012b0b80008041c0206019e70008042c0206010b70804451c020601118a49c08041c02060180000041c020613116003c08040206010b700080a1c0206010b700042c1c020601117000804451c020613700041c1a029706017000008042c02062b60008041c0206013370804452c1c02060180000041c1a02010060008041c022106017
  | 8, 0, 8 => 0x8041c0206010b3580008041c7102060170008040206013b0b70008041c020646017000445531c02060170008040206010b11700a408041c020601700041c0206011124708049d451c0206018009c3c041c02060173c08041c0206014482308041c0206012b8000010041c020601600042c121c02060170000041c0206013a6000008040206130b6
  | 8, 0, 9 => 0x2308041c0206010b80000041a0206010b6000004121c02060163e2308041c020601808041c020601131180000041c0206012460008040206010b1f70004451c1a02060170008041c0206018c70008041c3d0206017009c08040206010b7000008040f06010b600003c041c02063b62308041c0206015c8009c041c02060111708041c1a0206012b8
  | 8, 0, 10 => 0x8041c0201000b7000023041a0206016
  | 9, 0, 0 => 0x41c0206011160804451c020601708041c1a020601708041c0297060170008041c02010062308041c020601708041c0206010b708041c0206012b700041c1a02060169c08041c020601708041c0206013b708041c0206011170008041c020613608042c1c02060173c08041c020601708041c020601137
  | 9, 0, 1 => 0x8040206010b6
  | 10, 0, 0 => 0x8041c0206016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff300fff00000c08c88c08e08883002003001c600fff300fff00000f8af8807500055070070070ff0f03752773751c6553f73773f71f777
  | 0, 1 => 0x75077075ff0f507507707500055c08c88c08e0888375277c8ae39aa07507707500055fff377fff00055075077075fffffffffff00000000
  | 0, 2 => 0xffffff00000000070070075ff0f5f8a300f8afffaaf8af88f8a00000c8ad88c8ae39aaffffff00000000000000ffffffffffffff07500055
  | 0, 3 => 0x7507707500055c08c88c08e0888000000fffffffff8af88f8afffaac08c88c8ae39aaf8af8800000000fff300fff00055070070070ff0f0
  | 0, 4 => 0xfff377fff00055075077070ff0f0075077075ff0f5000000f8afffaafffffff8afffaa3f73773f71f777c7dcffc7de08dd0750770751c055
  | 0, 5 => 0x375277075000553752773f71f7773f73773f71f777ffffffffffffff3002003001c600fffffffff00000fff377fff00000ffffff07500055
  | 0, 6 => 0xffffff07500055000000000fffaa07507700000000000000f8afffaa00000000000000fff377fff00055fff300fff00000075077075ff0f5
  | 0, 7 => 0xfff300fff00055fffffffffffffff8af883001c600ffffff3751c65537527700000000075077ffffffffc08c8800000000075077ffffffff
  | 0, 8 => 0xf8af88000ff0a03752773751c655f8af88f8afffaa000000c8ae39aafffffffff00055070070070ff0f0c08c88c08e0888f8a300f8a00000
  | 0, 9 => 0xc08c8800000000070070070ff0f0fff377fff00055fff377fff1c6553752773750005537527737500055ffffff0000000000000007500055
  | 0, 10 => 0x375277375ff6f50750770751c055fff37700000000000000fffffffff8af8800000000ffffff37500055ffffff0750005507507700000000
  | 0, 11 => 0xffffff3751c65537527707500055f8a300f8a1c6003752773001c600375277ffffffff0000003751c655ffffff075ff0f507507700000000
  | 0, 12 => 0xf8af880000000007507707500055000c88000fffaaf8af88f8f00f0ffffffffffe08ddffffff07500055c08c88c8ae39aafffffffff00000
  | 0, 13 => 0x75077075ff0f53f73773751c655000000ffffffff075077075ff0f5fff377fff00055fff300fff00055c08c88c08e0888fff377ffffffff
  | 0, 14 => 0xfff300fff00000fffffffff00055f8af8800000000075077ffffffffffffff00000000fff377fff00000f8af88c08e0888c08c8800000000
  | 0, 15 => 0x3001c600c08c88c08e0888fff377f8a00000f8af88f8a00f0a075077fffffffffff377fff00000000000f8afffaa3f73773751c655
  | 1, 0 => 0x75077070ff0f0fffffffff00055070070075ff0f5075077000ff0a0300200300ff6a0f8af88ffffffff070070075ff0f5000c88000fffff
  | 1, 1 => 0xc8ad88c8ae39aac08c88c7de08ddfffffff7dfcedd07507707500055f8af88c08e0888000000f8afffaaf8af88f8ae0888c08c88c8ae39aa
  | 1, 2 => 0xf7defff7dfceddffffffffffffff00000007500055f7defff7dfceddffffffc8ae39aac8ad88c8ae39aafffffff7dfceddffffff3751c655
  | 1, 3 => 0x375277075000550000003f71f777ffffffffffffffffffffc08e0888c7dcff00000000c7dcffc7dff8fdffffff3001c6003752773751c655
  | 1, 4 => 0xc08c88f8afffaa000000c8ae39aaf8af883001c600fffffff8afffaac8ad880000000000000007500055ffffffc7de08dd000000cffe39ff
  | 1, 5 => 0xc8ad88000000003752773751c655375277000000003752773751c655f8af88f8afffaa00000008203122c7dcffc08e0888fffffff7dfcedd
  | 1, 6 => 0xf8af88f08fce88000000000000000000003821f722075077cffe39fff8af88f8afffaaf8af88f08fce8800000000000000000000c8ae39aa
  | 1, 7 => 0xfffffff8afffaa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff019fff490bbd2cc2ad2ce4acc75b65d75b3cebbfff000fff49000fc0fc403f925ffaf0870af0ff0f07646667643ce442d33d52d31b533
  | 0, 1 => 0xaff87baffff0ff52442252424a44d3fc3bd3fe4aff76466689b514bb03f03b03f000fffff03bfff490ff03f03b03f24affffffff00092500
  | 0, 2 => 0xffffff01b925bbaf0870affff0fffc0000fc06da00fc0fc4fc0db50089b99989bc31bbfe4fe600092500000000fff6daffffffff03f925ff
  | 0, 3 => 0x2402202400044d24c22d24e4a44000000fe46da44fc0fc4fc0fff00d2cc2adbfe5afffc0fc400092500fff000fff490ffafb879afbff0fb
  | 0, 4 => 0xfff022fff49044aff87baf0ff0f0aff87baf4ff0f4000000fc06da00fffffffc0fff002d33d52c01b500d3fc3bd3fe4aff7644627643ca44
  | 0, 5 => 0x76466652434e447646667e43de442c03c42c01b500fe4fe6fe4fff447406447403ce00fffc3bfffc9000fff03bfff49000fd3fd501392533
  | 0, 6 => 0xffffff0139253300000000024a0003f03b0000000002c02afec6dacc01b01901b000bbfff011fff49033fff000fff490bbaf4872af4ff0f4
  | 0, 7 => 0xfff019fff490fffffffffe4fff44fc0fc4740bef00ffffff764bef447646660001040003f03bfff6daffd2cc2a52ca4acc024022fe46da44
  | 0, 8 => 0xfc0fc4ac0ff50077f67f77f3cefffecfeefecfffcc00000089b410bbfffffffffdb5ffaf3871af3ff0f381b81981bc00bbfec02afec490cc
  | 0, 9 => 0xd2cc2a524a4a44af0870afbff0fbfe4022fe449044fff67ffff7deff764022764080447644227642ca44ffffff0139253300000003f000ff
  | 0, 10 => 0xfffe7ffffffeff2640622643c044fff03b00000000000000fec6daccfecfee00092500ffffff7649a544ffffff0249254403f03b02c000cc
  | 0, 11 => 0xffffff77fbefff76466602410444fc0644fc07de007646667403ce00764666fe47de440000007642ca44ffffffaffff5ffaff87b00092000
  | 0, 12 => 0xfdbfdd01b925bb03f03b02400044000fdd000b6fbb50078450f00f0ffffc3bfffedafffe4fe602492544d2cc2adace5accfffffffffdb5bb
  | 0, 13 => 0xae4862ae4ff0442d33d52401a50001b019fff6daffaf3871af3ff0f3fff03bfff49044fff000fff49033d2cc2ad24e4a44fff03bfff6daff
  | 0, 14 => 0xfff011fff49033fffffffffdb544fecfee02c925cc013011fff6dafffecfee00092500fff87bfffdb000fc0fc4d00f6f00d24c22524a4a44
  | 0, 15 => 0x7402ca00d2cc2ad3fe4afffff03bfc04900050b78d50b00f0b024022fff6dafffff03bfff490cc000000fec6dacc2c03c42401a500
  | 1, 0 => 0xaff87bafcff0fcfffffffffdb533af0870af3ff0f3aff87bac0ff000fc0e44fc0ffe00fc0fc4fe4fff44afb879affff0ff000fc4000b6fff
  | 1, 1 => 0x880980880c3100d2cc2ad3fe4afffecfeef6cfefcc01301101300033fecfeed2cf6fcc000000fdb6dabbfc0c00fc0eda00d3fc3bdbfe5aff
  | 1, 2 => 0xf6ce6ef6cfceccfffffffecfffcc01b01903f000fff7fe7ff7ffceffffffff880d350089b999880c3100fe4fe6f64fef44fe4fe6764bef44
  | 1, 3 => 0x77f67f03f104ff0000002d309033fecfeefecfffccffffffd2cf6fccd3fc3b00080000fffc7bfffffaffffffff740bef007776777773ce77
  | 1, 4 => 0xd2cc2afecedacc01b01989b410bbfecfee764bef44fffffffecfffcc8809800008210000000001300033ffffffd3ff6fff0000008bf410ff
  | 1, 5 => 0x89b9990008210077f67f7643ce4477f67f0001040076466677f3cefffdbfddfc0fff0000000009301033d3fc3bd2ce4accfffffff6cfefcc
  | 1, 6 => 0xfecfeef6cfefcc013011013000330000002c00900003f03b8bf410fffc0fc4fdbfffbbfc0fc4f40fef0000000001b000bb00000088041000
  | 1, 7 => 0xfe4fe6fc0fff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 185 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 185 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 185 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 185 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 29
  | 6 => 1038
  | 7 => 2354
  | 8 => 770
  | 9 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed58e886e776916be18da243e067d8c0d028060dc56acfe3bfd1575fbf10cfc7b5a82bdcae611c4f8e45489f8de9c5e983e0891f81e0f6254bd8ac884ba9d394364ed476332ce0a524de9966195e22e1149c87dc137533b9124f6a3606f786ca04c2c5b6046743000204f8a900df2f26007b4b3c
  | 6, 0 => 0x116222841128a7b5111ee2ff10e7a86710952ed1105c6049103c2c9f1022ddbf1000fe4d0f49d42c0f311da90f21e3bf0f0c92880efd143c0e54c2180e2463610df3eb700de430380d7bf7b10d3d90f00d2a11440d0f622f0d052be50cde6dfd0cbe3a530cb01a830bf2f82b0b6c87650b69d6800b49a3d10b3fb88d0a6414450a19ef0a099f26a0091b5e6b08de4891087919ff0838a80b0715540106533b140644a2cb063d13ec05ada71c0578731d055c646005174a6905171e070504166704bab5bf04a06d3e03fe10b503f15484035d240002911c0a0268eef60242b36f01fa43e601df7fda01cebff901c1395e013b44db0070b0dc0067fbb100598859
  | 6, 1 => 0x243f13d323840dc822aa11bf224f4a54223cdded223011df21f1577721725481208a8efc1fd9e38f1fd983fd1fd528dc1fbbaa661fb112c11f6e66bc1f09a8731ea99d5b1e0747611df6b0161d9d34d01d4a39ee1ce17dde1c80229d1c23e8ea1b7ffecd1b6061531ac720e31a9e02451a2b9d1b1a09210419e3673219d7a2dc195f86c518e3578118bdccbf18b71c4c18b1b33e187f7397184f26fd17f8d4a717ace86d175a8525173fcca6173f070f171f154516bf601b163af9c21634bba215a08b1e157a09c71515303f14dc88491480ffbb146e894813d2ec6513ce865113bddbe51327dd8d12a8bcce12a8906c1257b2d7124b072e1244d8e411baf854
  | 6, 2 => 0x3386333d333c765832fc7e7c32ec16cf32807102327eb8fa326544b332603d583230fe13321d0ba03218192a314416a030c08bd63060f62330556e9530326ad7300491002f7b3b112f670b4b2f387eb52f16dd022eee73662ecbc1282ea683b32e9707072e55452c2e19594a2de5383e2dd139c52dbe4d312cf047572ccbcc2f2cb405ed2c9221e72c84f2ec2be333822baf016a2b27ddef2b1f0be22af765792a86bf192a5cb8c42a59680229f9425f299a657f298fc0a22955e0572906ed7129014643285367de2851ea0127e84a9d272c207e26c2811a26b61e7026871db6260acbf525fa445a25f6535f257be6d0255755e424e5027224d47ad724c2625e
  | 6, 3 => 0x3f5d1b793f485ef03f0ce6833efa70103ebf5c103e54cfc63de6e0fa3dbeb1833d99a5313d8662263cf948e23ce2c1c13cae7f9a3c93e2f63c5d338d3bd37f5f3bcda5813bcc4b8e3bbf824e3b8ef4373b6f9b753b4290853b411b2a3b1b1b7c3ace6c9f3aa7dbfe3a9af2043a8ce5153a66c5d33a3af3ef3a3425e239ec9a3e39aa4f6c3940fc5039149a7f38ce83ba38a73b2c389380493808efd137fc8ae137bfdfc5376c5dfe373c0349370ef2c936abd66636a8270e3670261b363e5dbd36214d0035f2a6ae35e35c6635d6932635a9180135a7a2a6354f26683529f4693507634e34e71b0e34b49b2d34b0c9a33494991134702ab83405dbf233e199cb
  | 6, 4 => 0x4bb76e604baae2d44b70807e4b17d48b4ae701da4ad6b8ce4ac1eb5a4a92e93c4a1dcba3496f8d3948e58c7a48e46cb248d3e51748397c1447c30cac47875c6147623978470d0d914701a2b446fdeb9346e8fe4546e5db5146e518414688cade467335a845fe515445fcb3bd45bf225c456b35304503f0ff44d6ea3a446389a44444e7f443fc1d4d43f1bb5243cfd02243872a964379678b4366d76e432bb4624303f2f443024be842db0dc542bbaa2d4298d5b3426d9733426a4a674241c45042410deb423e788341fdb0a941ce4534417c5d42417ae7e741730c304160c317414480e4413ecd444129aa4941204cd8410f284640e0e81e402c71e63fb9c1a7
  | 6, 5 => 0x5dc5d6335dbd09885d9e8de65d57afe15d4bf4a85d4066905cfc81f05ced96425cb0f5ce5ca3fff25bfedc645baa3e935b5b8b7b5b54c5be5afc652f5a2cc3f45a1e72bf5a1567d95a0d072d59eb066759bb48c25958b68b593d0b1259356f4c58c8a76c58b5dffd58a3698a585e9219581521d9577e28155738c8965705861c56662e7d562c596855b7ac0b552376a754467e9e540cc155540bb5355391b86c537f0ed05358fa96530638865284f8ac526d780c51b439c451a3b2295190112650b2f7e3500d1b814fa237304f81807d4f0e13eb4ede262a4ec31ab64ec00c7a4e8eef6e4e2699674e024f1c4df8ac9f4d1ff2134cb0a50f4c0223554bf01d77
  | 6, 6 => 0x6b81c5c76b6d925d6b63ba316b4469306b31f2bd6ac2f19f6a7ded516a37dbb169904ec969828d8368f9ee5668d6547a681597e967ea1ea167d58962670534f366f267ae66c467c2666cae016640782b6631e0166602341965b460a9657276706571f5d16543eb2464ff1e7e64f952e7643c992c631e845a62d8cb5d62b4383f62a0bad1626efe416260cda6625ebad26250829f6221f75361da81d361cdb89361ae76a961880c92611e80c960c92d5c60b0d11d60824a576062430f606216ad6025372e60249aac5fd2e99f5fa1b2065f5c80d45f3c4d2a5f1063bf5f0da1405ecd2b015ea7463e5e9014945e458a735e23a7675dec9f995dea9a3c5ddc3f78
  | 6, 7 => 0x7bf6785d7b8df8217b602ba57b3832d67ade33167a98c0657a8bf7257a5b690e79cd3ffc799ae176796887ab79409faa78e4d34078a8165f789122ef785b082d784c3d10776b596c76d728e876a360e176791025765ac9a9764a84d9760cee1f75db67a075af67a3751630db73f0675873e20099736c3eab735c36d472d250c972c5acef72abef74723ff3427207d3f771c71b6c7151085e713a57af713237627110921f709b0c51703495747023fef76fc2539f6efe35746ec57b246e71bbce6e4243826e3412e76e13b8366e04f38c6df9fabb6db79b2a6d7530a76d55df3e6d50b4c56d3973236d074e006c5e9d666c3bcd976c2084ea6c0720976c062685
  | 6, 8 => 0x8ba0673b8b396a198b103a588ad5b1988ad5862f8ab2cf238a16b9ce89f5b81389ea70d5898d05a08989ed4889655ea3894cf45b894b7f00894adca088db829f888a45368869544a886826408846696388272ad88825b57d879e68a48743ee6b868ff329865897b1862eae4f8622955485a7f152856a29a6853ba65984ea33f484cb9c2484a1e07884689b4d8461ad4f835beb14833bb76a8339c4a8830ae7a582ab2291829be8a782507879823970c18213353a81ea047c81e51e228169c1c080dbdf5c80d73510806fa88980387d7c7f6cfd137f637e1d7f49df067f3dbb337f026c577e7f34b57e5dc07f7e0ef4d67dc409177ce92b537cb6fff57c9b8e99
  | 6, 9 => 0x9c8232f89c7227e79be4b17a9b88dbb69ac740289ac3ed139ab297509a6a2b509a651a409a2fb5dd9a28005299ef1dd798d15acc97fb237097efd19897ea573897d74501975ed578972b06f09719da8496e098e796a6284296053d6d95aa16c795805ebf95710ce99511974f94ec5969948420e2947d997e93e6972e939b4f1993763f9f936b3009936a0d269357cffb9347c9399300f7d392fd9fb492e86ba492c30f0491db2e5091b5a38e919d458191774a6690f9298090e36d7690525bf48f8d39078f35e3838f346e288f32d0918f2c92718edd14538e0d070e8dc13ff38d71ad8a8d5d6c1a8d0e12bb8c809c4e8c7abe418c5f339c8c0b847c8c0610d5
  | 6, 10 => 0xac251fbdac191658ac075bc6abbf60d6ab8fa38bab768fc9ab581427aafed93eaaf85fbaaac7e744aaa96276aa8c36f9aa232fe8a9b862a5a98398f3a9721bf1a96993e6a930c478a91fb509a9032beca8c92b50a8be965ea8816836a87131bda7e64a35a7b0e629a75b9eb3a74d1bfba6e20cc0a6ccbcd7a6b69beba6824599a5e581dda5e48862a3cf737da37e95e8a3548f93a3494946a31650a4a2c29491a2b342f0a27ec889a24d3e86a245c610a1fec440a1cf4a14a1a62b76a06a4c3fa0548169a004a7119fec316f9f4ebf2e9f2eb7e69ecad3fc9e7a1f269e4503029e41297f9e36c5969e28f5ab9de81d9c9dccd3d09d70bd859d10fc139c8f176a
  | 6, 11 => 0xbbb380fcbb6f543ebb3f33fabb19fc71baca7039baa9114dba964408ba6a7224ba5899e6ba108a5bba04a7adb98347cab97fc8ffb9707a85b9392744b9181cffb8eac0d8b877bcf7b834fc82b79bdc33b70cba31b6db549bb65dd52eb640a7e6b612da9bb604aa00b5da9890b4dee07db4d7e519b49fa8edb45aa1e2b435466ab3b21b96b3965d01b32bfcb1b31c17f8b2fbe44eb2eb5cb3b2a00218b29ee532b233f0eeb219bac1b20c714eb160e5e2b13c9edfb114986bb03177eeafd73875afc78d21af67fceaaef48215aeea7d7daee764f5ae952064ae2bd887ade9db15ad8c6fe0ad40f3b4ad35de0dad245454ac9ab39cac5f7f15ac5c612cac269518
  | 6, 12 => 0xc831d37ac7f28ae1c7dc2273c786c63dc75974f2c757de2cc6fa25ebc6f3f95ec6e581bfc66544aac5fefd94c48eeae9c4746629c40daae1c40cc921c3c4a733c3b6a8cbc3a5fa49c3872069c36f2174c32e2226c31b83c1c2eab7c1c2d474bfc2971d68c269577ec2285febc1d695d0c1afef81c123ef66c1106653c0dfaa11c0920075c02aa9f7c00c2e55bffcf3b1bfc27170bf958d1abf8eb4d8bf80a1adbf7c283dbf6a225fbf317348bf04b412beebbda3bed4d958bebd2cbbbeb6f92bbe646024be442c7abe171bfabddbb80bbdb06d7cbd4686eebce99221bcb5ee88bcaa8655bc7f0165bc49c6babc2468d7bc1706e2bc013629bbfbc9c3bbc765d8
  | 6, 13 => 0xdb14ea86da4df0f4d96a2915d8de4abdd88e104ed800681fd79dcfa3d77b2f88d76846cbd6baa7f0d5f68925d5d8bfbad5ca8787d5a4762ad4f8d84cd4446e43d36ef95dd36b1359d34f909bd2edcc16d278a9afd266ef9bd2566800d2526e28d234e1e1d2205d4ed1c5a1a2d1bf8f5bd19dac4fd167e571d11892ced0821865d077b66ad0679b2ad05adc4fcfff62a3cfe16f01cf7b966acf5b62c0cf41a545cf3512cccf0cb414cecc3dd5ce6a62a9cdff4568cd9a925dcd830333cd4f7048cce47c04ccd97be5cb5ace97cb552d1ccaf82cfdcae9fc62cad7f953ca781837ca636b07ca0f52d4ca0c5d3ec97f43fac8d66e65c8bebddac8b2d8f2c8597a77
  | 6, 14 => 0xeb68f5f5eb299d55ea5557d8ea4304a0e9d2dd78e9827d08e9556c88e9296c8be894e4f0e89035c3e884d77ce829c927e7cc2f50e7a6d6ebe78a7388e76a6c40e769929de6d63bbce6c2e979e664aa05e6527f1ce60261e1e5deb1a3e5d07981e5b045d7e59ac574e5185bb9e51701ade5161fbde4d60615e33255bee3311f07e23f800ce221046ae20a0008e1a0f5b8e180a375e11d910ae0cb3917e0b558c8e08152e8e05ad9f2e017b384df1c4d41dee57e85deddbc76ded30812de1c1dcede160c3eddf7f239ddb72328ddacc143dd82b20add71a4dadd6fe4c5dd580b4fdd4d4ba9dd14a80cdcf96d59dcf47b25dcea2b18dc077b95db53152fdb2c04c2
  | 6, 15 => 0xfbfe5ad6fb67b10bfaf00008fac83e9afaaeb4e1fa99b34efa7ff5d3fa709931f9dbda56f9bf6e3bf9a8b337f9963cc4f94acfaef8c1c8aff7f56088f6ed0248f64991f0f62b4b74f61649e1f59ab872f57fe96ef528b1c9f45fe691f45c0772f45139f8f414bef3f3b28264f3347d0cf28d05daf27c713ff258d763f1d855c2f1984fcbf188f9bef1750596f1218a29f0e30da0f0e113eaf0d8e625f0d41a31f063303bf012893befc2fb14ef259376ef02737cef022395eef4f959eeda308deec66e0dee894bbfee59d44fee3471c1ee0e07aaee05e675edb6f254ed7d0b00ed27e1eeed026febece83e27ec78e6d3ec58e4b7ec4f66d8eba48296eb7b215b
  | 6, 16 => 0xfff239c3ff31ea8cff1a6c23feff5658fec3e67afe4fb680fe4d1684fe19a631fdfbf995fdc052c7fdb8327afd76da79fc15948ffc0f7eaf
  | 7, 0 => 0x6ca2d0a069821270690e69f068dc3d4068d4b130674bcee06533b14064c071e0632a5a50620bd3c0618503a06094b0a05e0f05005b329cf05a5dd6605a46387058b2464057257a4056af0ba0567fa5105507aef0544cdf6050cdc2204fa6d9d04e13ce004da22f204d618c104d417550492bd91043d33b90417672403e863b503d235f903cc60dc03b569ad03afd08103ad58cf036a906203643482034f28040331cac6032ffe1802aba4e802a6975902828f6e027dd2a40265ec620235e7010229321f020a349501e806dd01e2920c01c4f96a01c3b20001a5ef430169c29200eb96d100bcc889008e8ae40089d4c0008025c0005feef200253bfe00242408
  | 7, 1 => 0xcfdf2310cbb9b490cb31c320c9f1b370c9832b90c76b2fc0c6d08f20c5be1980c1de1fe0c11c00d0bc595ac0bb355150bb25d320ba8a9e60b66943c0b51b6a80b3f3fcc0b0d46330ae8e6460ae4e73e0aa50bd80a92e5090a61674a0a5db90d0a5a9dcf0a51d1c70a3e81710a396b950a3643350a2c36150a2632930a13133b09f6c2af09e616a0097f4255096b9a34096ac2cc094ee231094ba77a092d9a5f0918ed400903c15308ef16a608ed49b808eb11d108d1236d08c04d1d089aa0f80895d519088b9c37087d4564086df8bb084aa39807fe25ca07f760fd07f3083d07e435f007b893450749dc20074686bf06e534f106e4120e06e0c14b06d1977a
  | 7, 2 => 0x146907d91405c61e13e81e5613ce865113b639f413ac2e7a138d4ee7138bc72e1383ce79137eabf9132f6d15131e1067131b184412e4a74a12c8c41612a8bcce12a8906c1293ecd8128628ed1268a31c126785641255565b1247d637123727b51229b72711e02a2911a8ad8e11a2fa93119997dc11936e711182c6e91149f2221105c7e310ee966510c7913810ae9f6f109959ad1082e40b105936d4104dd56b0ffae5910fc7c1a20fa701a80f9f8c4e0f88aeee0f5e8c8c0f4449ac0f2488970f232de10efc0cc20eed89e40ed51c0e0ed40be50ec4bc360e888f2a0e6bfd880e41de8b0e2bde830db6ae630d95f4910d6a41550d4c96070d4180e80d2f75e7
  | 7, 3 => 0x1b8f4bc21b67bfdb1b60776d1b4cc9951b2fe9a21b23c8ae1af7262a1af0de741accccec1a985c9c1a5c11a81a4d4b5f1a42518a1a2dd4781a19dd231a0a201f19ed676819d6e25419bfab7f19729319196c97d4196926bf1968ee0f191c8807190eaf2f18f64aca18f4e10a18f4153718f13c1b18e0f11418d1849618b26e22189dfeec18666d5b184e84e31846d4a618469b1f182bf8cf180ab9ec17ebe64817bd685317ae66cd17919cb61779a2ad1747ce4016e4f06916c879a316c4ecbb16c300e616a73b5f1699027b1681bb43167bf1121656f99b1635ced615d61f6415b7bc9c15907a51156f272215613a2615554fd014e96c3f14d5f8e8148ebdcd
  | 7, 4 => 0x213b829921315ac7212bd5322112506520f3cabf20e5768320e11eae20c3557f20b6d82820b4d99e20a37ff720a238c7208cb32420814bc4206d00e32051b98a204cfb9c202d96912014b8842011cf641fe54a321fd610481fd0b1ef1fcf789c1fcef5c61fbbaa661fa3ca1c1f90ee121f904b671ed60b071ed2190f1ec8714f1e9a33da1e8ab49f1e6353211e56cbc31e2477dc1e1b1b781dfefc6d1df5c4f81df400891df3a9141df39f961de04d2a1dd645d51dab82391d7fe65b1d64beba1d00799c1cb356241c9ddb011c9385c61c92106b1c8640f01c743d161c5e2e211c54452b1c1695531c166f5f1bf4b44a1bb7adc21b9b06e31b91cdf61b8f8cf3
  | 7, 5 => 0x27a1009427872db92773e486273cfc3b273a431b272400482709b68a26d06c1026c8b5c626b6092926ada6e026a960d426a60199268d43432675e936265db1f026594296264570c026144d3626099ed525f197ff25efe98225ea529125c7b42e25c5372925ab0e2825a5bf7825a39e9925a2fee7259918d025836aef256f056d25613c1524bc32c9246f838b244f7a0a241a19e723dff6a623d6f87323c83e5b23bebf212399309c2371f15e2363757d2328989d2317cee32316e1e122f4630822b12ef02296124d2287964f226f301822111fa621f0ebfc21da66e821d0d1c621c06e8b2190501221883b5721701c682161cccc21536014214d3e85214525f5
  | 7, 6 => 0x2e2316352de664b72dcf06922dca65fb2d7eac952d48cd4d2d3b72e82d0b08af2cfd4cb22ceb381e2cca49c02cc710002cbfb75d2cb67a312caf054c2ca5acfa2c79ea952c60eef42c4e51f92c3fd6182c002f4b2bfbe86e2baf016a2b8962062b8260c92aff1c0f2afbe5a92ae6ef722ada82fe2ad101ba2aa950482a5f79ad2a3e98622a20277c2a07de5229ecb9ad29bfe79b29b615c329a3cdc7297400f82967649129548cee293af780292cb8d4290c466228fbb79628f8703f28f432d328cc0ea028b7dffc28acf73c289037b82870b3da28708577285eafc8285b1271282ec36b281da14c27f2ae0427e176d327d27a5a27c003a927af0de927a4a849
  | 7, 7 => 0x340c055d3403b3df33f8bf9833f5467333e34a7d33d9a15133d2580433c27b4033b3dc6c33addc963393eff4338b1457337ef3c93376f8993344fbd333281bc233102a5c32f6d27b32e95e9632d4864e32c69f3432c4a66332c2068732ac8e813247800a32447a0d3219776631be316231b52cbf317904b9316156cb3158118230fb29e030fa01e730dac11430c97941309c69a1306461c73062345c30556e95303247ff2ff9064d2ff39f242ff0c8502fdd25e22fd90f922fcef3112fbba9302fb2927d2f98e42b2f953ec82f5b45012f4f8e472f3d7c162f2fa5122ef590472ef118992eee210f2ee11b4d2e9119ab2e8cc1e52e6e33e72e680a7c2e43c3c1
  | 7, 8 => 0x3afa570f3ae45aa93a99cd023a5377493a458a983a4179283a3b4fbd3a1fbb533a1f30b23a12eddc39edf010395514e4390b92be38fe2d8738f9f1d038a48b9f3893beba387cf532385fd14f385e3e023809d1e037fc8ae137f723b837ee6b1137b2cada37b130ac376a4f69374100aa3736cc063730adb3371fff3136f9e5dd36f914db36f1a5a336d40a5d36a8270e36817d76366721783666efa43648c2b73611028335dc57f135db239335a264d3358f846f35895b0435823129356d3bf9355b3601355a85df354c0f9d3532e67c350e8d4334ca683934c730bd34b9fec534b0ddda348ee9a3348302d834824e4b346473883459aef93454778c343baa9e
  | 7, 9 => 0x40b04b794093cf93405380cd403a290e400b9dc23fe11e263fbcee743faa646c3f9dca253f5fe1ad3f4ed1d33f36e8fe3f12e7d53f0ea2f53ef2b2903eadf8b13e51fe3b3e41d5433e2a98cc3e19f81b3e098a5f3de6e0fa3de6cc3b3dccbcab3dc8296e3dc651123da473e03d9603653d8957bc3d82fb2c3d71fd593d6b71c53d4d45463d4d12c53d2434913d1fbb2e3d1bf2473cfb4b213cf948e23ceaa2313cdd86b93ca51e343ca233863c9f81c53c7eb0e93c6977bf3c5fea2a3c5d338d3c3a00f33c1c44223c121cd63c0e27453c05e1c63bfbc27a3bdf9bf93bd37f5f3bd23dc43babd8623ba453603b7a7d2d3b1fa0fa3b1437703b119ce33b02a7df
  | 7, 10 => 0x486b9cc548606377484042f44830af334807b8db4804f0f947fb78a847e5621747be732b47bb8b7d47b57730477ab962473a6d924712418846ea14e946e2ca6946d9577146cfadf846b17d4546b09930469151e14627f96445db788245bd00e645a49808457f588345661be64561370c4547719245256a4c44e281d044cc4762446609b644637b7c44462f21442d00d14421a80f441fad5c440bbfca43ff470e43fc1d4d43db200343bdc42543bcd98743a70ae5438e2b93434d00234330491842f3c9fc42d567a842d4ec914298d5b3427e80294222f01b421bfeac41c7521f41ab955a418f7b7241794a504173da3e41730c3041588a44410ec54a40bd4a35
  | 7, 11 => 0x50fcb6f250fc017750c1a5e050a7d0d1509f8ca350836d98506db2785067d0f3504b97f05040d64c5008758d4ffb3acc4fd423654fbcef414fa4e9104f961a4d4f55c1734f3f67de4ecd1a174ea882354e8225634e5aaf8b4e5a8cf94e31041e4e2ff7f04e1ca4aa4e10be834defa2b84def43ed4d5504014d453e1a4d2f3c8a4d10dd8a4d0e53624cb0a50f4caedb654caa099a4c4f89514c495fe64c41a4724c36b62c4c2e2dab4bc0d4de4b60c5b44b5cc0de4b491e144b2460544b17d48b4af5ab764aee95694a65bfe64a6005a64a4cd7ba4a4cbebc4a07ce4749d837ae49c16cfa49ad9e8449916648495678b6494f19304906e25f48ae4b264887d501
  | 7, 12 => 0x56f2aec856f25adb56d3c25556abf8c156a3343e56951586567c9fe456337c845604927d55f8209255f262bd55e7a0d655e2aca655e02ec955d9162255ca845455c50fa7559b09525593c9de5573b036553eb09b5539a68b552ca0295522f61055172d92550243ad54d197f454c8497554b71aea548fcd22545424d354453dff543785335431b23f5414ab95540efd8e53ce6a5e53c3f8a45391b86c538ed0be53272c7c531f29fd530dd6955302965c52f219fd52ce996352a138a652996d6752751fef5271f78f526f455b525ccee852504350523c84395226ff28522332d05221cafa520b52db51e13143519c3b7e516061af513f75ad512fe88d510295ac
  | 7, 13 => 0x5e7afffb5e1f89135dbd09885db7a25f5d9e8de65d995c535d959d415d6c2dbd5d470a605d42352f5d3912945d1815015d017f515cf0c0825c92f3005c7658015c2c90b25bfedc645be7e2d45bccee735bc2e7e05b9b72085b96e4975b6d297d5b4c7f215abd25a55a9cf1fb5a99958f5a95afcd5a757c235a715b805a711b145a656b815a5b59785a50936e5a357ed25a2cc3f45a106cc359cb464e599395ba596d061b5943b165592a4abf590f36fe58ec85ee58e3a888583699eb58224c15580cf400580aba2258039e4a57db40a857d412c657c2bfa1578a7e975789f01b576429cd575946075735f67a57359e815722e12557213a14571af9ba5710d068
  | 7, 14 => 0x6625159d6604d82465fc5d2e65f1537665ebb291659ce0e765840683657276706555e60364ef0a7e64c5e90e64ba9d136493563e645e3d006452eb0d63fe5a4f63d45e74636b9dfc63637177634dbc1b6326e6f963006fa36245d47962415fa3623567bb62125aeb61cd3b2561c7627361bfce0461b1a3f561ae76a9618f8ef76184e8be617feb5d6139d0eb6130f73c610788a56104bb21608a602b6088d7de601407685ffed7895ff2ebbb5fdec53c5fd2e99f5fcef7565fcd3a315fc954d95fb0237e5fb0106b5fae7b465faaa4325f9ac98d5f83829a5f42ff6e5f3975ba5f13a1b05f0cc7435f084a655f05686d5ed1d7c75e88f3ec5e7bfcba5e7b8a52
  | 7, 15 => 0x6c9f13a56c9518756c873f416c6b07056c5e9d666c502f716c4d15d86c453e1d6c3019736c2320c06beab1006bd4a1b96bc7b2ce6bc2830b6bab9a0f6b95d5b26b77d9276b6f4ef26b6da3eb6b66f60b6b5844706b3af8516b3017626afc23066ad963c86ac4e77d6a5db3226a4ed5a06a38ec4f6a161b426a10009a69cae70769bc6b2669904ec9698f8f77696d0f21690e25a2690749c568ff09d968ea371768e057d568badc8d68832f49682d4ebb6821124f68025c1d67e36ec267d0bec567a5dec4679b211f677670876772202d67712c07675a94b067598af76742a7d36739e7116722ad00670425a966eb5a2f66c44fa466bf6d09668c788066731261
  | 7, 16 => 0x7307025a72e5912a72c7a5f272ba3b11729b2e077279e761724243a3722f623071cfa26f71c71b6c71c312f171afb55271a8d4f0718b260871784562716649f2715adeae71541dde7148cf8b7132376271006e8f70fd72ea70e8ab9670e3dc6970d99df770cd5ae470cbec1270be6121708c39527026e8ed70244ed2700eb7ac6fd024f66fc2e2136fb2fb396fad33bb6fa45a446f4a1e5d6f300be06f2eb18f6f0fa7db6edf7c9c6ecf3bf56ec57b246e9f61156e83e6036e7696f56e6a04f06e6656486e550da16e4243826e2c4aa86e0368886df9fabb6dc7a70a6dbd01f26db6f5ff6daab9c76d6bc3106d1216af6d041d796cfd717f6cd163926cca2606
  | 7, 17 => 0x79cd3ffc79abf2367993c5dc798ccf51796641d979499bd27947fe6c79409faa790c63d478ec5c8c78ec302a78db4aa878d0df7878c49a0a7881ab04786dfc597862d6897849d0247823d24f77f91bf477ee46d777e69a5177dbe41c77d4988577d2564377c666a777b45ddb7781a0a37775c56f77496a0977323623772ab2d97724a42876f54e9076e3013076d0c1e376b692d3769f16427695efda768197287669dadc765f42f5762a3a1b7625fb8f761777c475f001ec757b653c7579e84874fb6bb77497a71974381a6273e5a4f873e0128273d1733373c5c32c73b11193739f40e6739d6ef27397502c739214897371dd96736c3eab732864177322a3cc
  | 7, 18 => 0x80e61d53806fd193806d4965805c8dfd805a568b80515383803b486080383f3b8032d812803070bd7fe08fc47f7cb5047f75d5c17f6c93bd7f4a638f7f456aba7f348d087f328afa7f2ae24b7f0cbaec7eed067d7ed0a91e7eb5102b7e82f9567e7f01357e7085547e62c7897e387f3f7daf3cfa7dabbaac7d96ea5b7d8a94607d87c3987d6e9ad67d59f21d7d4a419d7d2554457d1bcfb67d0f3df37cf70da37cf5b31f7cca0cc87ca79f477ca027e27c85f1297c3b9ef67c34289a7c2e85b57be1634e7bd66e1b7bc4a8807b5ee8917b5dc4677b103aa87b04d49e7af3b7bb7a9eb29b7a8096417a552bc07a4717407a32e6c47a12260f79fad49979d53504
  | 7, 19 => 0x8808c2b587f853e68738119c87303edc87276c6e8724adb5870c485c870115af86d960d486d42db286d28a63869aaed58698154f86453eb986355d73861a5c8185e2a80485d1b7bf85b6fcdc85b1d8b385925314857f37778574e55285721f6a8529ebd28528d8d9851f3e1e8515b8cd84edaa7184c8f40284c6349984c0f15084b1beab8498e7e7841371a883facee083f3c8c783df4eb683d33bbc83b63187839ce2a7832ab12383240ce48302b3d682ce7b9982b5af5382983f53828f2ba38277192482656536826131b38252eaa18239b85182121041820be6d681eef3de81eb3d0c81b7b31181a2966481957b358130b34b810886ac80f5fc9980ec46be
  | 7, 20 => 0x8fa4fb548f73c7e18f6eb9328f2f8aec8f088a868efac92c8ecc8e8d8ec451bd8e9e33698e902fad8e5910f58e2eee348e29d7d78e24afd38db72a9c8d7869e68d76345a8d62c07c8d3bd3218d145d498cd297818cb5433f8c89107e8c839dfd8c3d8abd8c3afb688c120b358bf682a68bd8281b8ba0673b8b7e8f3a8b3cc4688ae2f1388ad48a0d8abc62618a8d37428a814ffc8a7a9db88a65c16a8a55b0c88a2f7db28a1656d28a0f033c89fb74e689d0fe8389c7447a89bf680789af8da289aec08a8998ffc9896dabdf89463607891c2945891a900688d4431e88c5534e88c3bb4f88bf987188b6d63c885ddb1f885da7408856635b8833f5518826df32
  | 7, 21 => 0x97bda31597941ecf9785ee34977147d6975ed578974a5a39972d529c96f762a396f46af096f1393896d0132196990e539691d3cb9677bd2a965c95899651b4a5964c72dd96219e209603bfef95f0bde495bfdb06959ee8589590b85b957344d09553881e954a07bc949a11839493f2d89492ddb294872291947eb6bd947cc7b294726a869466b5f3941fa722941f45fe93bb4563935f4f1a9353e87793501530934f2dc49340ec709316e1b792e032d192d202369289fbce92646ea3923924e792352ad992185802921287d0920b519791f26bdb91ecb7d991cac90e916da47e911fadd99094369190115c5b8ff73fd78fd5231c8fcf0a838fccc2048fb5f930
  | 7, 22 => 0x9e702b1b9e5912e49e57beac9e4ff7719e33d4ec9e08b2919df4f9a79df165509deb9d439dcf7e389dccd3d09daf64909d8d6ded9d6001c99d3f16bb9d3df8079d17c8749cd5fbe69cc2af719ca75a479c73ed129c6d66999c4613889c44bee19c3461a49c233c8f9c14133a9bbb16a49b624f859b5f67d79b5a06fd9b52b2589b205ca99b1d4b609b0e75849af1f8a09ab8455a9ab180269aa9e49c9a9d4eb79a8bf7aa9a67f3379a4707359a3c86029a399e549a1dcd2a9a1ce59d9a1c8ce89a1bdc969a066089999c1609998e521e995421089944d26b98f5ebb898c6cc9598a20661989a6e7d987023bc986e80b7984b90c49836ef2698032c5597d1cea7
  | 7, 23 => 0xa4d4300ea4c4e036a49c6728a47406cfa4490adba4484375a408a2cda403f25ca3f6f2dea3de66afa3cf737da3c73aaaa3572acaa34868fda33ce8a0a33be304a333f748a320cff4a31efd93a30f43b0a2f4105ba2a9a9faa2a0d34ba234f10ba22151bea2171f1da21667e8a204a732a1f4e361a1e7ef97a1b636a0a1746973a160699fa14b3eada11fe7aaa116a24ca101dc92a0ca5129a0bc3159a0b577d0a0a58af5a09c7f18a093d74aa0855b69a072054ba06bbb55a05aa764a0548169a03a73baa03392daa028cb9c9ffe73fb9fc856e19fb5551a9f7eb5b99f75ed569f5bd9559f56ae149f2eb7e69f0c24059ed42a8b9e8649f89e80f06c9e7b41be
  | 7, 24 => 0xab10afb7ab007fefaad1f4a3aab60831aaaaab15aa8ef7e2aa83bb48aa6547cdaa375c87aa29db81aa0163e3a98d929ba98ae791a9840b23a9818b2da9744f92a917ebcda8dc7571a8d0e661a8c61426a89c906ba88e2dfda862bd1da85e41a0a85af744a84a90f6a84135a5a7df1306a7de8c1ea7ce698fa7bcea0ea7b6abeea7b000d2a7752a14a7737c15a75d4f65a7352dc1a72b3a68a721479da6f8f8b1a6b3cf90a69d391fa697208ba6768364a6578d2aa640a41ca63eab4ba6375980a5f87e3ba5f33676a5ef21d7a5da4240a5d302cca5cc6a95a58567cea5773733a5695ebba53f8738a4fbd245a4f18a74a4ef6b11a4ebb0fea4ea42c4a4e58793
  | 7, 25 => 0xb22e5d43b2295fe2b1e9f931b1ce41b3b177d426b1612315b160e5e2b158ad0fb157a81eb1498684b146c193b11e78c8b10a3f49b0c74a2eb0bd8805b08c3973b044ba39b0443e12b0288482b0231d59b00c731fafedb434afc2d7e0afacb969af9cdcf9af957413af8c21beaf7e5c2daf78aea8af6cfa4baf572221af2bc6ccaf250e7caf1d9f44af1c0d65aeb28736ae8c1e47ae8ba1cbae7a07f8ae619b76ae43e66cae3eb5b2ae3d2a08add95b2cadd89541adb1d04aadae2acaad7808dfad5c62cbad400959ad3a86e4ad1aed5face5f866acb391a9aca5b365ac906d29ac584a90ac2fad80ac191658ac0d8531abea1c8aab8b1150ab7e2dacab377bdc
  | 7, 26 => 0xb8997bc3b8835ffeb87a7005b8750d6ab86683b3b85e0dceb82ebfcdb82841cfb827d0a8b8110090b7d57de9b7c03409b7beecdcb7a54ad1b7a17b5fb79ae05fb749d50ab73f38ddb7074dd1b7012f7eb6f86a26b6c4937ab6aa4e00b6423a46b63f02efb6187b80b60aa1c8b5e1844eb5c25901b59cf503b58b1f69b57e6b57b57ac8adb56264b1b52bb7ccb5259a42b4f6aef2b4d28f2cb4a3af31b49aea04b4892d2eb46771ebb46067c3b45384a3b448d8a7b442d94eb426fbacb40748eeb3fa7eaeb3c03e33b3a676ceb3a2aa65b392fd0bb32f5becb32650b0b317cf0db3129c5ab2e9e77ab28f99edb28ec94bb28cc84eb28a89fab275c1e6b274a0a9
  | 7, 27 => 0xbfe9728dbfc27170bf8928b0bf851e63bf6dea7dbf666733bf28eaf5bf24e7bcbf1f539ebf0ad265bf04b412bef99761bedd76e6bead4927be695d85be54e56bbe45ef81be3bf042be390894be36b069be04d134bde751e3bde508e2bdb59ca2bd8cffe8bd16353ebcf03cf9bccbccecbc9e6e98bc878051bc570937bc3e1591bc2b40afbbecc5edbbdea910bbdbb2cabbb4f983bb9f5d81bb96819fbb7b7f1abb5f66ffbb49c479bb3f33fabb0732afbaf4be4aba910802ba7508cdba5fe039ba506113ba47a138ba0bd188b9f78960b9f6f76eb9cec865b9ca7d3ab9a8cac8b9a82248b9a03988b96455b7b93c22e9b91f90c3b8f95d6bb8b97ddfb8b4c543
  | 7, 28 => 0xc8346f2ec825829cc8122111c80e2f6dc7c08386c7b9162ac79e44c6c78c0d48c77496fac7309714c7230208c722d832c71fc81ac7147b79c708d5a6c6faa50bc6f48042c6d9a3e1c6be53a1c69e7be3c69e7530c5f87b2fc5a7e8ddc5a1bf72c553eeacc532c1fdc52d6e65c524134fc5164066c4f3c18dc4cf5180c49e2c96c489c356c466dd92c421d5b9c4107e2bc3f04a81c3e22da4c39e49b8c37fe0f5c35a0575c3409628c32e2226c3101f35c2a56e5cc29f33dfc269577ec2582b12c23b429cc1f081bbc1d02702c1b1df49c1959e42c1637e35c1438dfbc124aa0ac10c93d2c0df4715c0ad9bb0c0aa5d7fc0a94172c0324461c02aa9f7c00aaad9
  | 7, 29 => 0xcfed907acf853fa8cf73c5f6cf0fe20ccf0b2d9ecf047b41cee3b9f5cedf9572ceaabe3fce8a0b2ece8368cace766a17ce5f7625ce403cb8cdfbffc3cdebb28ecdeaf39acdaf83bacd4fce90cd43454dcd2585cccd20b155cd0d9aa2ccf8af74cce47c04ccc52a17cc8df8c6cc5dabe0cc30f993cc2a050dcbc67032cbbcb7cecba098c3cb9f0c58cb8c3f13cb78ada8cb6cf6becb3a78bdcb349801cb1e139ecb19a1c9caf82cfdcadcbb49caa8f2f0ca8b2c30ca7c3cf1ca6c5fc3ca4db1a5ca374c7cc9f8ee7ac9f3d846c97e9765c976101fc96fe6b4c95c5c37c9499d82c92b194cc900de10c8e2cba9c8e26496c8a0afe7c89d7b8fc88bdcdec87c4895
  | 7, 30 => 0xd647910fd6279ec7d616616dd5d51448d5cc949dd5ca8787d5c34813d5b0b094d59bfc3bd571cd3ad56e2ed0d5443201d50993dfd5081364d4f0f799d4e65e8fd4dfb9a3d4b5a9d7d4ada4aed4a3bcb0d47d3279d41890d1d40806fed3dc1b95d39eec29d35f5289d35d4250d348fc3ed338bdb8d2e347b4d2d954e0d2d82b2fd2c8eb9cd2c7c583d2b65212d2a175c4d2829fc5d27f6d55d271ba71d23c8d64d2205d4ed2098388d20731ced1d4b423d1b1b30ed130e37ad12e70bad10ff778d0eed897d0e632a5d0d31777d0b92cb0d0b2fbe9d0998f79d08811f6d06fa9abd06ac56ad0331c19d02ab901d023bb42d01426abd008a737cfffa44ecff10b82
  | 7, 31 => 0xde9849e3de50ece8de4dbcd2de49688cde20735bddc8da88ddb43528dd580b4fdd4c907edd332c75dd09945fdcba6b17dc7ccd3adc79da45dc6374cbdc56894adc46d9ccdc0b8b92dc06615adba270bddb4ac3addb3dab48db35421cdae3d806dad3c4a1dabcacbbdaa45531da7f39dbda6a175ada655f17da4e3c2ada3971f1d9e0ee8ed9cb3932d9c9671ed9c3afa4d984ba31d96a2915d95b6233d93d87e6d933afb6d916e5cfd9137c0cd8d69c0bd8d63aa6d88137bcd871e3f2d864cdaad8114742d80abeddd80abb2ad808765ed7f5b952d7d25a00d7ad4458d79dcfa3d793416cd77ba68ed73f0427d734ab98d6f1bbdfd6e2b88bd6c7c103d64c4e03
  | 7, 32 => 0xe6a67a04e6a29096e694d16fe67c845ee64c55b1e6343ff9e5c7f42ee5bc345ce5728106e54da510e542f83be52648e8e4c2d473e4a9c7bfe4966ad9e47777d2e44a5e60e39e53bae39b1c31e392eface3866ba8e356b114e34dadace32f3b3ce3156161e3154e4ee30df211e2d0f16ee2ca9982e2c0314fe2a3a791e2785dd5e27552aee264e5f0e24b0abfe20e65f2e1f6e0a8e1e47322e1e1222ae1d29937e1b29b41e19d28aae187d3eee17ef874e1555f30e14e448de1410c7ae13706dae10d0180e0d36f7fe0b85613e02e7baae02e55bedffb16f0dfddf97bdf99d6a4df7be3cbdf6ad04adf68f3efdf541160df38302cdf138139df0bc77bdeb87221
  | 7, 33 => 0xed8ab639ed7b3b92ed2d3eceed19e3bfed14e65eece2987aecc20354ec99ef6dec83f7cfec5ed828ec3e9ef2ec20b13cec1d97a3ec1a7a9bec15bfe8ec0e5227ebc3d50ceba52384eb97d1c3eb9304d6eb8c4128eb72283ceb676dd0eb2fc48eeb2e7917eb00fb13eafba58beadc87a5ead47602eacca4d1eabefb5eeab44034eaa78c21ea720840ea4304a0e9e08265e9c57a7ae9c3c2e1e9bf0dace9a4ea40e9827d08e9556c88e93d90ece922a171e90fd60ae9060583e8ea5ac2e8cf8ba4e8c7fbc5e8bab8e2e89fb0f7e8962499e884d77ce848e2f8e847af82e8216d20e80e1a5be7bd6f55e79d5b38e78ddb80e72b167be71705cde6d3c175e6b27ff1
  | 7, 34 => 0xf2d2b8d4f2d02965f2ccc65bf2caac3cf2c6f385f2c10465f28ad33cf2751edcf26e0304f2670b65f25ee065f1f9061df1e406f9f1d95b6df1bc7ddcf1a39538f161492af1411580f136cbbdf1195156f11829cbf0fcd919f0faafcef0f343e2f0e80b01f0e61da6f0e4d49bf0d81ed1f0d31038f0cc6f54f0c49457f0c046e0f0be3d76f0a4ef4bf0296f4df025679cf0241cf5eff26048efae69a2ef95be8def8df65bef7db586ef6634edef5e2fc4ef4b19afef37a9a1ef2e9b0fef2c4c96ef0efad1eef4f959eea09446ee985603ee95d47dee91d2c2ee4102f7ee343295ee2f9d1dee12c54dee04b134edf34286edd56df6edbfb8f0eda01207ed8d83bd
  | 7, 35 => 0xf9502422f93a5051f9294428f91b138df9091736f8d86693f88e1f1ef8806e93f87cc516f874971ff85feedbf7f54a0af7ae3710f79f96bbf786ff07f7813a1af768559bf721c153f6fb34a4f6bce05bf6b5bc52f6a4b60bf68f2ba7f68ec12af66671a5f65218f3f62fb43bf61649e1f60f6f16f60e6587f609c22af5ed89eef5d8cd65f5ccef89f5b29c5cf5aca487f59ef3d0f57ec026f5733a2cf563e839f4f214c4f4e61d0ef4d2a7daf4b349d3f4b303e2f48e01d5f46969daf4679897f44f1ff8f44d4acff42bd9dcf42435d0f4211c37f414bef3f4081177f3e08fc8f3b09a9bf3a8a818f3a1f4fef396896af3733036f3702408f367d1f7f33eee0f
  | 7, 36 => 0xff9ff7b5ff6b8c42ff640b3dff4da10aff46578cff3d1588ff3babfeff123350ff002753feff5658fedd3cb7fea6267efe7deea0fe770e46fe69f639fddb38e1fdcbce57fdc30601fdb6fa3dfd9e190bfd90beb6fd676c26fd5f990ffd54d27afd32634cfd03f230fcb56f5efc615586fbfcccbffbfba3a5fbb606f8fbb1e519fba57992fba33aaefb870272fb6b568bfb50f6a5fb4c14e0fb3e6e67fb2e4632fa7ff5d3fa5d4e62fa554296fa2bdd19fa25ad8bf9a8b337f996cb88f9963cc4f96b7c3af964d1c6
  | 8, 0 => 0x13b478a2132f5a0212d88d1712c7ac7e12a036a6128177ed11f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10af5719108a8de80f1c517e0ed96cbf0eccb7400eb2ba8a0e532e160de1f81f0db6ae630db3a33c0d95e17e0cda57470cd4669f0cc838990c9500f20c11c00d0c041eab0b203b970b15b6280af1fed60a9f6c030a4a180909efeca509d69a7109703723092808eb0907828d08cb2a3508719fb80801277907f8bba507f0d024075d3abb06940e5505c078cc058c8cb80544cdf60499b2c10451cc9a0426a54103e5727603490f6b0346c6ec02183851019bcd0d01737d880132a60a00f26ece002f4827
  | 8, 1 => 0x28a5bcb42870b3da280d857f27d93e0027a4a9782563fe192547379b24f1d90e24c639ab244d7067240356ad23bebf2123937e8522f2b3902238b79e2205790021f40ce021d460ea21b4474221a9023c20bd10b4204508b51eb180c41e21c84f1e08fcca1da0f8bb1c91f0b51c8d2d2f1c7f660e1c567a591c3bd1d81c1160c61c02e4e51b30b0d61a51558f1a3039c419b15e6819959b0d19728323196926bf194eea6e194d07b418b98c20186b8f5c18097fbf17c2485d179ba5681773f9151742223f172371541703b38d169f5cd9169ad4dc161ad833159b56a6155b070715303b8814f312d4147be17a144456111439cce4141f8fdd140ddc3213ec0a33
  | 8, 2 => 0x3f643da43f1911403e22f7d83de6e0fa3d9cd9ed3d41059b3cc117773c5cd0913c05e1c63b8c25f93b8834553b6b92a33b0612303a9cdd1a3a4a87f9386dc6753860df7e384956683818317e37fc88ca376a4f69375c328c36fa74a836aa1577368f6cac35e35c6635a83339356a86a334bd92e334bca48e33ac494933833edf333c765832db8bcc32c96d1e3284d74d327eb8fa3263f9b831b30d7c315f0dca3116eaad30a9414830797d6f3069bd2d30187380300d39e92ff1212a2fd10e1f2f55b7b22f1086872ea7d59d2dbb214e2d6782ad2d2b64b72c33b3742b7a0cc62b384c952a9cb8fe2a339e2929bc3f2e29ac83962990644b292c0d9728dc6999
  | 8, 3 => 0x54bb116253fc1e26532569085310cae852e2f8d752b23514526f455b51bfab7251bbbb7551b439c451a2f1b551529dc4512e3a1050c1bb7d50ba5f8b4f85907a4f4e6d214f1c75a54f01e97c4d2f3c8a4cfebf194cae6cf64c8d80f44c50a0f34b8b4c2a4b0d46544a0c99e049e5240849dfd61949a1a3af493d4cfb4937a4af490e14d748be36e948a30f4847f7376147aec13b479295b94749554c46d95771465f78f8459a6236455fb1d0452bb7f644aae86244333198440fed9243cc419643cb072843a4cbbe43a4bde9438a0115436b49e5425dbedd41cd32dd41ba41a041a234a6417604ab414c6349411da5b740f62fdf409f8ab43ff1a89f3fd242ec
  | 8, 4 => 0x67a3692b679e3ab8679b211f675a94b067360e8c6722ad006716b47367108e5266ea28f0664b1a33664a2e4d6640f86d655e0be164d6e24c64bb1a68644d15206438425e63ce0236639e21dd62a89ff7626efe41621b7fc562125aeb620d6f8d619f6a456139bdd8611f665760f5b64260c081b760bf4dc960965ffb6091d25860364b426013f4555f6ce3e65eec2d245e6214035e4e7aea5e471a635dfdbd4f5cfc81f05c6c86d75c0fa18f5bf8a09c5b8a9b545b1760205a910ab55a44828158bcfd2358871ddb58652e3d57c4634856cdce4e56c7b29456a65876567ab1f4567057c4563d6c9d563a36375619d07f55e7a0d6555e780a5516b86d5514da2a
  | 8, 5 => 0x7e2a903d7e0ce9f17dd7bdf57db3707d7db0481d7d601b887cc8e7197c7dc63b7c3a52057c1b05047b84bff87ac3e1087a7938dc7a5ac6337a51c304795af53878e4f5a278d7caf1772f6e9576cf8eee76abcfae7673e45e7663a7c676374ac775a33707751d0c7d74e1c74f749a204b742c1b037414985b73f742fa73e927a172f58c2c7278be2071e3fb2171801e447082196870227bd6700149d46f1f7e7a6ee55b736ea16f056e13b8366d6ed5cb6d42739e6ce0bd3b6cd46e566cb455396c96dad26bf5ec266bf2d3266bee9c076bd02c766b3d020a6afb3f026a75398c6a20792e6a0e5a8069904ec9690b0d3968f8c50e686021f6685bd80f67e36ec2
  | 8, 6 => 0x943d5a6793080b4c9301e1e192bd4609928a057692427637923c767591505196913e368f90dec3a2903af60b902d5b0c8faa1b9f8f66a91b8f0950aa8f0252678ea9ee8a8e3118c78dbf9f568d8425078cb80d3c8ca877188c5ba5cf8c53b6888c27a7848b1d15ca8ac1d3288a3f96dd8969c35588c3fb858899f1fd881c49d687a84624877f470c8726336286bb2776868acfaf8646d6de8622955485db428985cf5b4385b3ccb185a3bc0f85823cea8513d73f84fccbd184d0ab2d84689b4d84135e958374ea79836a9b7e8319913682fc9636824f20f681d2870381a2fbbd816c4ed881477311813745fe8130b34b80d29a398077f7197fbb0c1d7f2d59fd
  | 8, 7 => 0xa52b97c7a4d2166aa4c92733a451de4ea42a80b8a3dc3944a3d3d878a3ac4ce7a32c9765a312e913a304b735a26835d3a203df1fa184c90da156df12a0bdc985a05927dda04f7c21a039bc459ee8568d9e60f45a9df24a1a9dd97e959d717a869cf9c3bc9cee05e09ca6bdbc9c6b500d9c31e4e49c26fc249c0a3ca09bea8a5f9b4c7f429b0e75849b0132a19a8d182a9a80d3c49a7af97c99d4553f99661cd89941b91698fd6fd798e90a5598e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b897941ecf966e67f0964fc4fc96019b3795cb9afe95a70165956af0e495546bd09542aab194ea215094dbd1b494ab5faf948431fc9452b81d
  | 8, 8 => 0xbb359065bab4727aba7a062eba53eca2ba2b822db9fc0058b8db3bf4b806c79fb7acf0edb7794bf6b612da9bb51da5ecb4ed1118b41a71fab40dd47bb399a266b35ff266b1f1f8aeb1838f47b158ad0fb141b29ab110084db0b06ff8afe37ca7afd73875af8e44b8aef48215ae745bf7ae6ff2a8adcd7c31adb8d1c0ada97aa9ad1f9a1cac584a90aba98afbab768fc9ab7128a0ab2b8525ab1ee052aaea7c7eaabb0592aa7319c3aa70fe3daa6baa8ba96bd003a92e1f67a906a98fa8fdcabba8fc3611a8dc75baa8d53ae9a8aceb64a888922ba83403ada7de7870a77db8c7a64e8b36a5dd0329a5c5513da5937c4ea58567cea57263d1a54e664ba549f6c7
  | 8, 9 => 0xd111535ad0bc3a17d0ab1f49cf7791e2cf54f589cf46f35bce16f6e3cdef810bcb78c448cb694c08cb41d630cb3cc489cad34aefca965058ca94fea2ca93785dc9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c8edb51ec88323f1c87c4895c7abb727c77d5d96c66c1ee5c6579413c613a061c5ca4838c5af49adc58557c3c5742e9cc55b362bc5547d17c52d073fc4da6697c4cca2acc3e57ed0c3827a75c3753fb4c33bcbb0c3101f35c242cba7c18ac36bc169a7a0c0cf08e9c08ae272c088584ac02126d4c016ba9bbfeb7902bfd6d0e9bfb0bb14bf942fc8be2c3e52bdb79b24bd95ab3dbd4e9e51bd4946fdbc64b401bb67486e
  | 8, 10 => 0xe95ac8b5e8f3ed30e8a9e5dbe892c0b4e76e1fb8e72b167be68136c5e5685c65e5563db7e50d18f3e4ee680be47a7377e45de151e4386609e3cc9162e3a3bb46e337d007e27df1c3e23f800ce1f09bdde0b0bd65e042b81de010dfbadffd34dddfcb65f5dee0faf3deae0fc1de2570bcddf5fcc6ddce86eeddc8da88ddb2f137ddae2572dd44ebefdc851221dbff73e2dbe0235adb7c6105db4ac3addb2c04c2dabcacbbda70651bda1ba67fda067d68da025fd3d99ad6ebd963f390d916e5cfd8ec7b58d7cf11d9d7c1c93cd753c3f4d6d37c15d69e5019d676da41d6494dafd58f793dd544585fd4034cd6d3ba0645d358ca24d2b37aa2d175aa0ed11892ce
  | 8, 11 => 0xfe5a0e72fe09dc14fe073c2afdf7bd66fdf4a2a0fddfc652fd1304b1fc4e4806fc453af5fbd97b37fbd7e007fbadfa39fb1f7172fab21684fa4e329af9d0f0ddf9294428f8efc2edf8ec2452f8a2ddc1f8350b36f8037aa5f6a010b9f63e7977f5b49804f4ed8e48f4da989ff4c886ecf4643038f3c7c4c5f2894adcf2084b3af1dccc71f1af9c79f198da04f071128bf029aa86efdc7d24efb5a3deef2e9b0feecba126ee9a4055ee18b783edacebaced71f1d3ed03ec8bece124ddecc677f9ec9f0221ec663512ec4ae460ebeba476eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feac36ef1eaac3b0beaa4b7c1ea5d0618ea4304a0e9e3dfc4e9b88a37
  | 8, 12 => 0xff652815ff1a6c23
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871debc1d1430b160e5e2b03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae77cbd18269904ec96356820c62a89ff75dbd098844efaef6448b58423ef2c9303d084ce7242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a01024602003640a048c0400c0a1a8618000109018123010012a8a81c600003050d300c00000100c09180800002040a205000000b18a4000025402038c00004a98a07180000004540a2050021a8600c6000000000000018008aa2860980000d905885301000008a10240a000005502881400c0a1201180800004200a201003188a81c601d9400164050000000000070820000000000003ec9000b102803d942016425004000000003082764c0058c14000000000000005c8464d5029007b28002c80a00f650c0590d400
  | 1 => 0x40301c60000460c5008c00008c82c86980001152140a3010021a0101c60000008d4048c00004282c84180800850080a3010018a6a024600000000000840c008c90a841808000603812300000b20b2026020036514028c04008a80c05180801090180a3010023262a186000000014028804008c8280718000000000c41040000c0b2106020000806028c040084a1001180800003540a20100328428246020045402028c04000102c84180800c1430c0300002320b1826000043402048c00004c82c629800019430412300
  | 2 => 0x6a81440a0000081420814000000000003801000590130100308808246000046085008c0400a221280980800000180e200001828600c60000650c5048c00008c92a071800001a450c5300000000000000a004350c008c00008698a86180000004500a201000000001c2060000094048814006c82809180000154200a301002186a0046000043002038c000062a1807180000060590c30000230608046000042508018c040062a286098000118504c530000292a22026020000114038800000d22840980800000080e200
  | 3 => 0x12a8681c6000046416204c0400000000000200081420803010000000210204000010802881400c220286180001801540a3010000080a1040a0042016424c04000000000000800c100812300000b20b1826000030416430c000000000000040000042002205001320702460000460c5038c00000000003083801182140a3010022a0301c6000061101038c00006a82a051808000000012102001b20b1026020042515028c040000000050810010c0180e3000022a0101c600000000a04881400c228286980000004540e200
  | 4 => 0x11402881400c2182091800011820402301002828a10a6020051109204c04004080c05180800062501230100102400246020046416424c040040a1001180800000180a20100000070244000005414028c04004002c409808000225012301000000102440a000000001840c004aa1807180001153040e3000000c050246020045514028c0400c00aa07180000c10080e300001aa030146020000002028804008c90284180800002540e2000022aa21026020025406038c00004080c0918080000058c1200
  | 5 => 0x228a21826000006914214c040084814091808000202812301001aa848146020042485420c04006a80405180800004300e2000023040900602000010102881400c218207180000000080a2050021a8601c6000061101048c040042a1005180801193050c3000010a8a1026020046141214c04004c82c86980000000500e20000210030146020000016420814006ca28071800019443412300002326a0246000005414038c00006002c60980001182040630100308a0a186000021494048c04000020209102801080080a301
  | 6 => 0xa0a1040a0051514304c00008c1aa20980000004208120500004030246000042402018c04006c8820718000195038123000012a84082602000000001040c004a982071800010c058c1300002326a8146020042481420c04002c82c40980800d9104123000032a840146020020515028c0400429aa0518080195028123010030880a1060200610c1430c00000000005082801844040a301002320a0146020046416314c00008c10a40980800d94000e300001aa8a814602006050d008c00004c82c609800000042508205
  | 7 => 0x1aa84014602002040a048c04006a902051808019440406300001320a024602000550c038c0000c29aa05180801190588530100228a21026020043002018c00000002a05102801014000a3010030840a106020065101018c0400ca102091808010851081301003108a8146020061081028c04008698286180000c14300e30000312a0a106020046145304c0000ca212091808018450508301000008a814402003150c008c00006c82c84980800d90500e300003084082460200304d4048c000000014091008014d51101300
  | 8 => 0x40702460000460c1300c00006281c091800018d4140e30000212010146020026414038c00004ca00051808011921412301002306080c60000464c5048c0000848040918080000000811050021a0301c60000304c0048c0000031a80918000081424803010010a840046020006914304c00000028005102801154500e300001828a18a6000042002018c0400ca182031800010d0181230000232409006020065081018c04008c102051808011920406301001b20a0146020045544304c00000512809180800c54540e300
  | 9 => 0x312808146020020402048c0400a221a6098000141450c5300002306298260000000164348000000102091028011920412301001028a10a6020020508018c04000000000004800c10180e300002180b21a6000062501400c04000002c42900800c10181230000308a0a12602003050c008c00006298286180001954300e3000021a8a81c6000026514038c0000c2a1284180800854540a301000b20b2026000000816430c0000c2a1a8618000184454813010000000000014005110d404c00004ca2801180801894140a301
  | 10 => 0x232428046020051514204c04008c12a20980800c500812300000000b21240200464c5008c00004c8820518080099104123010021a0100c6000043144304c0000849aa05180800d5430413000031aa0a1860000460c1038c000042902841808000e3501230000232609806000042508028c040084128011808010d03812300001828a81c600002140a048c04004ca28051808018142508301002326080c6000045481028c04006a90a051808011925012301001020b2106020020402028c04008aa2840980801014000e300
  | 11 => 0x80a00400000010904880400000aa07100000004508520100000828244020000101048800000021a20900000004350c200000008a18a400000010c018800000028a841008018d4040e300002100b10260200204d5028c04008002c809800011930412300001b28a0046000045514214c04008aa286298000000058812010031a80a006000020508028c040000000000058011851481301001320a0146020020494048c04008a98a07180000c50590c3000018a0101c6000000016204814006081c0918000184454c1300
  | 12 => 0x62a1840000001090288040000182011000000000812200000000a02440000000c0038800000021003100800003141220000000a2a184000000101038800000000409100800000080620100000848044020000114204804000018209100000004200220100000628044000000016414804000020a809000000043041200000000b21840000000c13008000000212409008000041412200000000021020a0000085008804000002c8090080000404022000000080a0040200000810088040000100051008000025012201
  | 13 => 0x8a90a40200000c14308000000288809000000020480205000008a9824000000081200804000000007080000004040a201000004080c402000010900881400002286090000000511012010000080a184000000141430800000018a071000000043402200000000302440200000954008040000000010810000040508201000006081c4000000006048800000000001082800004140e200000008a9004020000081008814000010a8410080000050122010000084a1040200001010488040000000090828000005905200
  | 14 => 0x8090240200001000288040000180091000000042505201000002a8144020000094008814000020a01100800004140a201000008a004400000014c414800000020a80900800004000e200000008a00440a0000145204804000002a071000000035500200000008a00440200000c101880000000008088280000059082010000062982400000010d3048000000128011008000042080201000000021220a000011531480000001a809100000005150d200000008408240200001152048040000218011000000052105201
  | 15 => 0x8490040200000d51048000000282629000000005901200000008680c4000000041048800000010a40900800000000a101000000a8144020000041038800000029a80900000004050020500000861804000000041028804000021a0710000000510c12000000082a184000000002018800000012a20900800002140a2010000086824400000008142080400002884090080000104122010000040814402000014c404800000021a629000000020012201000004282440200001050088000000102091008000050508201
  | 16 => 0x829824000000109048814000002805102800005050d200000008490a4020000000400408000020005102800004350520000000001002040000101304800000028a609000000050485201000008488240200001010188000000100051028000043501200000006a00440000001012148040000282849008000020012205000008480c40200001153008000000280849008000040402201000008a8824000000101018804000029080900800004150820100000a2a124020000115104804000020a4090080000404c5200
  | 17 => 0x180200000000020040400000002088080000000851010000000102202000000001840400000000108080000001011000000000212202000000041440000000000308000000000c1100000000010020a0000000404404000000080080000000010d100000000018a20000000004204040000000860800000000012100000000020020a0000000104400000021280900800005250520100000a6a0a4000000149404804000021040102800000501220500000a021a400000010100881400002120510280000434c0200
  | 18 => 0x20a20200000004004040000000090808000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xb0240a028050100701c030180200406024020200701006014020100400c020040000000
  | 6, 0 => 0x9023088210801f0501e03c1b0741c0481b0581a0641805c160541403013048110400f0380d03009
  | 6, 1 => 0xf02c0ec310e8390e0340dc360500e0d4340cc320a0310c02f0b82d0b02b0a8290a0270980509025
  | 6, 2 => 0x14c520e803048521445013c4a1384d1304b11c4a1244811c461144410c3d108410f4400fc3e0f43a
  | 6, 3 => 0x48571a46819c66020261946418c62020611805f13c5b1785d1705b1682c13459160571585215454
  | 6, 4 => 0x1dc531d8051d42c1cc2405874014731c8651c44713c701bc6e1bc6e060091a82d1b46c1ac6a0b405
  | 6, 5 => 0x2307522c8a1c8862248821c2c1585e2188521083208601f881200361fc7e1f4401f07b1e87917c78
  | 6, 6 => 0x2789d2709b1780523494268972649825c96254940604724c21248910385f234911c0212408f2388d
  | 6, 7 => 0x118b02bcae13cad2b01d0501b2a0292acaa2a4a828c8b038a429ca629460290a31a0a2274a12809f
  | 6, 8 => 0x2f4a82188b2f0bb0803e280b72e8b92e02c2d4b7080b612c8e1946502c402d4050d0b42ccb22c468
  | 6, 9 => 0x334cc2503d138731b0cb32894324c831c870242c238c61f4c514cc430cc2304052fcb9300752fcbe
  | 6, 10 => 0xb07d368d9360870146c35c2c040d3284b200c93358d5350d316c7a0b0d22e460254d1340cf210ce
  | 6, 11 => 0x39475390c01f4e31d4c3388273845e17cd3014082748e1c4e037c6f194a12fcde374db3704f36c76
  | 6, 12 => 0x13c0c33cd33b0b51880e3ac6b3a805030481ac3f13ce73a40e1203f15884038e8314b839c12158e6
  | 6, 13 => 0x3ec9d1dc0f03cfa3e4f81d412078f73d8083d4f43cc4e3c8f13c0082fcef1d4ee3b44e0142013cdf
  | 6, 14 => 0xb0ff1f47727cb80507b1e8aa2a83e1dc3e384653bcef38cfe0a05a04853048fd384c90a036358fc
  | 6, 15 => 0x418b634c191788b0390507905410eb2d9030580904016054df2c05e40870404ff18c63030034004f
  | 6, 16 => 0x3f43227c310ac2a00c2314c0e424e14202708c5f41cd3224e10a0d62245f078ff1a0823c0824185f
  | 6, 17 => 0x160ad4481e2b51144c5344911188db298a51484e1f51043ce5298a51dd0e4310d13c401190c42d0a
  | 6, 18 => 0x469192d8c1300131686006c134441b04c093186414c05015171911845c0e0c85545915450ad0642c
  | 6, 19 => 0x499250a5240900948c311383617c701ad22099210cc0847c704811e47c964791d4702646cc109414
  | 6, 20 => 0x3d47e210824c0784bc233007b3d47f45c404b85f4b07a4b4d84b12b13d2a4a4793612800d271e42c
  | 6, 21 => 0x244780b06717c944d067025124cd2e1b4944cd1e2284f4cca50382c2353223931234581285c0b005
  | 6, 22 => 0x1bc7b2acd6014651a13c4ecb42909f4e9394e09f4dd361d517434601f497260c04d4531946304892
  | 6, 23 => 0x21cf80213b1ed4032877160fc2f1402dcca2e4183f1394fc7c0587c4793e2e12c1192c1bc704f4c1
  | 6, 24 => 0x149652d4a5254813d4721146514862394425c8750d42240c60d886250c603c8b27c77448602ad41
  | 6, 25 => 0x47c2c3ec871e8094d94f1f42934c8d5380f1f4142804f3547b33d4d00cbc270933309c17d4832d4c
  | 6, 26 => 0x218c34255519412014b9424600507b5480e1d95454d523b4a30204f2f1512c86e06d500d82c37d50
  | 6, 27 => 0x2e55614ccf3d86a4b0d13d8d150cd354c030b06c3d4c35602c218c831d570140b23cb839d5627d50
  | 6, 28 => 0x385611e96046836548f83851a1e95f578655741224cf91f55c3d15b3ccc95687337c4e3c8d356453
  | 6, 29 => 0x17d2a49c2e051673a4ff59863384e808414498630156538d26170e31bd6458cd6238651950d5884f
  | 6, 30 => 0x3dc822d093348624156c209093c5033c47d030d33b96b5356a1acee5496913d681ac7a4052a21527
  | 6, 31 => 0x5cd0a1b84f4e4050a1712d972414085c42840cd65c1391996f079012d56e34c08385065b41e3dca1
  | 6, 32 => 0x194ff160083941e5d00f00c1413c7637c4f
  | 7, 0 => 0x60976604681a02c600143257d0217600c2e5fd7e2d17d0217a1dd7c5dd145ed7a5e5785dd7603975
  | 7, 1 => 0x630601818a61d900a0602018f63914030626358c62c601018a624032018861d865d4036098561183
  | 7, 2 => 0x1ed966719b0a19a61cf53240c6648466197658086549f0219418193644e7648172198f1d45321991
  | 7, 3 => 0x6a18361da76987d69408675a42106568da20d98761da100da06700c108931d59c67d9e3859d5e884
  | 7, 4 => 0x5d5b10d803219a00a1a96ad95648e1195b06bdae6b5ac00dab0a07d5d875239773255b6a85068da9
  | 7, 5 => 0x200814c60015b86d4096dd874e8601edb662c60101992507a6d44064068659b46818b6cdb21018a
  | 7, 6 => 0xb1c15d850701bf635b2325be685bd2518d61daf6717621003640e7239bc5d5bb0219c6e87d6e428
  | 7, 7 => 0x15c95ddc824d806e9a15e1c670470714605f09323d7e71dc66559500dc5711996718339dab70dc2
  | 7, 8 => 0xc6064068179901c1bf61dcd17c42201cc670405d8c96c86519577695cb0d80800ce76e995601ca
  | 7, 9 => 0x6ec0c14d945d57f7480c0200c27dc95f9c72389f0d9d100d920500e61d806540864808741cf73894
  | 7, 10 => 0x1f5a275d9213da37587d0205368da31f484050c9758e7751872a8b4679d50d9cc73c86751d174dc5
  | 7, 11 => 0x32493674d639caa5f08e0205377060665971f47d6d58a219db769d9201d8325be5d58b71d801000c
  | 7, 12 => 0x251863847b61de070c936e98868c055b1df39d7713dde24d9e73005775c5621a3731b9219ad6447b
  | 7, 13 => 0x5fc6000c58654400a1e35fc531d5876e17e60183139aa0a028024e71d5e22383623cb873de100c93
  | 7, 14 => 0x794280200813c60668846a1af685a3211821f5c56acb85f4366c9a1211e45f06827dbe61dac78003
  | 7, 15 => 0x1f40527c5339d87799ea1f5907a417051e36d5be789e85e9e71606527de65e1311e98278175211a8
  | 7, 16 => 0x6046500ce700de06480867ded385cc61408218df2e1d71f4937b1a513d9e05c687a98e161eb7a5b5
  | 7, 17 => 0x7c9d5325f178408781ee37c7d7c1cd7bd917b987021af641995e094325a31947d650c967d900200e
  | 7, 18 => 0x76d7f6d587601f37158300c0314c7d021de651f12b07076dbe0217b7c1c57b99c785ec6e8ac21195
  | 7, 19 => 0x655f66d45e4507d611c20397c5e1950218b39da1654086bc2e385b90208627df517c585dc036fdf4
  | 7, 20 => 0x725c7181f75e008749d8715bb5e1146a5b960c840207d300b818005600085f42c6d47d2e0401ec53
  | 7, 21 => 0x7ece7451cb7edfa13ddb5f00c71460218537e45838408325c000dc1648586d5f81d5de5e0536f1ed
  | 7, 22 => 0x7504f39dff61c031ec4e24d7b6007d049c514c60211fa7f82c14de16bc537f5fc7edcb385d6735fc
  | 7, 23 => 0x60d8403df745114806000b1927d893714085f04f775141d408629ba685de7759038465600b80a0c9
  | 7, 24 => 0x641d8021a3641ba61c4f021bd6a5c47d9900219c64d950200879dcb69d80610941e8140319014d99
  | 7, 25 => 0x49f84c605648c972d9a030e12d1cf64a0400da121191188b8025e20a1140384f80c5f808c06d5b5
  | 7, 26 => 0x6118881df7021a51f5b970dc763c037dc9f6757800c7d819951f40c4c49f6f99a325f00d8082e19d
  | 7, 27 => 0x27c7d1d4536ac686c85f00c052e053639db5d87b735f8820b8180e7181766a58b100087308668c60
  | 7, 28 => 0x14de94e9b5384e7734124e80961c86601d11a1ea4e9b0684537a5947044f0b9f32b08466c6832578
  | 7, 29 => 0x6a8846b803704656f40c1a1a97060924dbd648087ed9c78c28021ef671146bc035f1af00d987a828
  | 7, 30 => 0x2507524d9072d75641765eda10480e68c050b8651f4031f60a1d59927c62691946505f1ece7195af
  | 7, 31 => 0x6e4606160b325991ed877e5751082c6e976629d07f460731ec734126a42c1d4421d44f251935d894
  | 7, 32 => 0xd9c1d5b31d5b41d5987808f27ce16f18a2517768597031ba764286f40c61d906e82c0b0086284e
  | 7, 33 => 0x65c5f7457d671d71f5e400c9f7199c14d80239c100dd72e0086c428671d839d9864cc961dc205180
  | 7, 34 => 0x601e62d09f00c7d5d808325aa23a0d5fd83048c9821978301713808628620387561dbf65c031d5c1
  | 7, 35 => 0xa1c97897c325970a1ea62c60100036c4e71d5e21f48465c8e6758b1edc173440834c9818e16c40c
  | 7, 36 => 0xd9c6c98602403848e164db714dee24e116c9d7722101820f61d8267a0e101871c086604605f1f4
  | 7, 37 => 0x6c987781dd7ad77109946a5aa101a96419900e0f7ad8700d9039deb00c7d39ce71617c02093705b7
  | 7, 38 => 0x685b056c0884c7b0a1866a8e7739e419428021b06a9a3020141edb36c98b729cd450a114df982db3
  | 7, 39 => 0xa1f07c4037340360dbe815f17c1fa1819514c861e9ee4503662dc97e8407bc05781ce71453601a4
  | 7, 40 => 0x61dc100cb870458031b3601ad6601239c68239c6704b66d5926859f3859014daf325f16d1fb161be
  | 7, 41 => 0x219939dee1947d688507d97d6a808049771a1f6628b85e1a3238c9629a178dd9048036b0586fd87
  | 7, 42 => 0x6717f6289f0b0535d80e6857f180601817c6bc626e9956c4035fdaa1945f324685e1900500c1e97d
  | 7, 43 => 0x14c5013d75021fe30008664086e084211aa1618c655a785028714c97048473c367149e6bcc91e875
  | 7, 44 => 0x61de400ce723a1514deb60894651772e08f1c1ba219a3640867d08e5f1af7a0c97f8092119c19436
  | 7, 45 => 0x7311485c86654084e4536548f00dc12117c65036859947141280dd9021e3021756860a5dcb80a0c9
  | 7, 46 => 0x18187020753849468c287c88e384e1015ce62c60101e0049900a0401f4e737dc1180941947b14c58
  | 7, 47 => 0x715e70202861dec705c523860211f821218715c65f9812109f14c847c5c22d1c51d40300d87751c2
  | 7, 48 => 0x7c068624e781dcd1a0141820f6d5af7305800c86060aa2199d2d07d7e0e71f4e11f493715ac725e0
  | 7, 49 => 0x181ea7a5b761cb883d780317c5e21a03def1ede8864b86dc0313df3685ef81dee0218a6f9bb6d4b8
  | 7, 50 => 0x7207b39c931f48425191735a25ddd100cc96407b56d146940368dd16657661c2c00c03715781f59e
  | 7, 51 => 0x1f5ba1896c7c9eb27ce1664082185f61ddb7257c13dba6658700da9715fe0500376c8f1958702036
  | 7, 52 => 0x5b0b824d7d13c406a9e35e1b986de127db53255b6bce7695867846070c0e83dba76d6c1f47b14d94
  | 7, 53 => 0x6018a741a100dcd6bc80855786f09f5f8087e8756bc03661957e094211b86ec03031980a07d14ce7
  | 7, 54 => 0x8108f645965fc4f79dc0325ed021cd181877a89f161e8021b56844060c096bdd00218f765f861e12
  | 7, 55 => 0x6499e1f59563d90649cc7adb12180361d770221d5897c03005638846c5a900c08685dd7b18e79e1c
  | 7, 56 => 0x87dd51d4aa2d1ab6800e1947d39da1879d024d87451ab629830a07b24da163c680218a14c9439d39
  | 7, 57 => 0x630753241862c7d020e16d57768df1325990304f6fded67dee6019c020081f59561c75050c966840
  | 7, 58 => 0x3c4f048e782c088098c8480803e21715ea7e1e9665a98480c020085d6201947d1957c6009f13c08
  | 7, 59 => 0xdf36c1b06d460779e5020125e07d7cc0c1019b101f783cc924d9227dba6f84071a046c60f66592
  | 7, 60 => 0x705c77b99013c84600502e0c07aa22188e17399568c5f6bc937ddb0601ee1d5c02e04e6e5ce00e14
  | 7, 61 => 0x1f40c020e1759be1e97b7c1770b0930a1926a4e78197c5dc0f7504f655ee654e1849d11f5cd5e053
  | 7, 62 => 0x78c280200813c536a5e8730032189468d873019b13d9027c703259214c603848466d91020030a177
  | 7, 63 => 0x7b89f0247b7e47b760c91f58724c70195ae6a8091a08661c8600daa4509f00da171d830205f63ce7
  | 7, 64 => 0x70599211ea665ec67c4e0a00e629e188c5f7c80c4c40361e050b07561de1021f413c536ad9c8207b
  | 7, 65 => 0x5d991a09f0217d7999c7dc12385ba2e1ba6702819414705a51f5776a17c56d9382d886d462650b4
  | 7, 66 => 0x6a8847e1aa82a0b2e00879d80654088119461d951f5aa8282e7e06014ce76617f79dad6bc40809bc
  | 7, 67 => 0x39d9567008648090a0406185339daf1a1766845321009211aa6000c00d9265dd1325b06a0092b1e3
  | 7, 68 => 0x161a472408031c11f5fe5dd7a61d9f14c53252241c00c00c6561c03139a62b0e16ba0664840718e1
  | 7, 69 => 0x68c0514dc13840f2107d6d0e7720e7161805f1a373086670937059f049cc021ce14c032197621987
  | 7, 70 => 0x6ec147e41273086705c97e4057f00e6ed83196258721d01494194086dc7a634050205864c9368494
  | 7, 71 => 0x628406e4606285883c36020e114c60899f16019683c03385ec650e7301766a8080a0e100dbc6160b
  | 7, 72 => 0x7e1c17ed9c39c2c0d9a12e00889dc77e1e4015fc7ecc981dcb691a10a13a14c7d23c088100886dc7
  | 7, 73 => 0x6e85f5e1d1655af8a4945e008655148207d160b88a1c2
  | 8, 0 => 0x71e368e2378ca368d6348ce328c4c914d877e07d8c0038bc0314df81f5b98b8538aa2d8b22b8a853
  | 8, 1 => 0x902400223f8f9a98d639020538f2348de328f63c7363b8b4538c1f88e8c98b6391f62a8d9f800db9
  | 8, 2 => 0x7e22d904038e62d14e39021a99049f8f8758d8038f62a8ed148f89f14e3c8c62a9063a8aa3d90403
  | 8, 3 => 0x8b0088b5b98e5a18be3d8d1f88b8088c403904538e9a18b6427e0038dd878b62e14e407e22d8b1f8
  | 8, 4 => 0x1d4038fe2f8e6368ba2f8fdb990e378f23e8fe3b8e23b735f83263b1f408022398e6328f2428ae2d
  | 8, 5 => 0x8e40814db98fe2f6e4030205345053906300205390e3f900536a49f8e23d0222c902348b1148e9a1
  | 8, 6 => 0x8de2c6e6318f0088ae417e22d8bda19062c8e6308ca378b6418ba4214e2e022408f1b97e22c68639
  | 8, 7 => 0x1d6408c9f802234022368fc538e1f890db96a6398f63900cc9021f88e63a022418aa3d8ee2e61e41
  | 8, 8 => 0x8ca406e4758f89f6e6331d6428ba328ca3b900039049f8fc038b6368ba3e00c0814c530223c00e41
  | 8, 9 => 0xe3a00d878a87d8f2358b23b00c758d63d8e6398d6308ba3a8ba3000e3b8ee406e6307e18700e30
  | 8, 10 => 0x451f88d6416a6388e40814e3014e2f905cd906406e6406e6418be438e24100e2a1d5f88e47d8a803
  | 8, 11 => 0x6862e8b237906388fe2e8e23300e398bc758f22e902428fa2d14c7d8e6346a62d8aa4290a408b636
  | 8, 12 => 0x90e371d5b914c7d901b927df827e2b8c2407e09f8e63490e4190e3400e2d8b0030205390a368f003
  | 8, 13 => 0x8b808021148ca3a8ec088fa408e0538aa371f5c78b2348f62c7e1cd1f4c98c9f88e8088c23171e38
  | 8, 14 => 0x8e4038b07d8ba2f00e2c90e408ba3c8bc088ee3b8be36020538d2318e63d6a63714e398c62e90853
  | 8, 15 => 0x8c636908086e49f906368d22d6e62e61e2c1f631021b98c8038b5a18b2418b22c1f62d90a2c1d47d
  | 8, 16 => 0x71c080223a14e426e64314c75324038fa408e63e8e6318b62c8f2378d47d8edb9021877e23d8be2b
  | 8, 17 => 0x8ba390223314e4390a3b8da438b4038b4538aa4314e32905f81f6356e47527e361d63d8e63014e3e
  | 8, 18 => 0x14e3a6a5878e2328b9f88f89f8b24102237904038b49f021878bc031f62c7e23c00e3f8fc128b803
  | 8, 19 => 0x3247d8ec121f62d902396e6348ee2e8fe3227e428fdf890640735a13262d8f40890e408aa408f075
  | 8, 20 => 0x8fe3a1d5f89047d00c53686378cc038de3e90c038ba437e1f88ba2c906328fe2e900038e4087e09f
  | 8, 21 => 0x2053326341f5a18dc038e1b98f62f1d45314e3890a389063a8f63d6e63e8de3c8dc538c6420223a
  | 8, 22 => 0x8d62e14e418e1b914cc9902309023e8ba2e8e63690e408bdb9450038d1c79024127e2e6a5f814e34
  | 8, 23 => 0x61c038b6318d62e14e418c62d8c2358c6308c2316e63c9007d1f5b98b2348b22c8aa396a62c00e43
  | 8, 24 => 0x8fa35
  | 9, 0 => 0x1d49f1d4751d47527c531d49f27c9f27c531d4751d4751d49f14c751d45327c7527c9f27c9f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 7 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 8 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 9 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 10 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 11 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_416 : ∀ i, 416 ≤ i → i < 420 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 416 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 420 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 606 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 606 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 162 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 162 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17932766222040795357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129373__k11_aux

theorem PEqualNP.Outside.V_meta_129373__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17932766222040795357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17932766222040795357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129373__k11_aux.upper, PEqualNP.Outside.V_meta_129373__k11_aux.lower⟩
