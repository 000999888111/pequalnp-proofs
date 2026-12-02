import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129349__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3333f0f03333f0f03333f0f03333f0f03333f0f03333f0f03333f0f03333f0f0
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xaaaaaaaaffff0000aaaaaaaaffff0000aaaaaaaaffff0000aaaaaaaaffff0000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f0
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xbb338800bb338800bb338800bb338800bb338800bb338800bb338800bb338800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa22aa2288008800aa22aa2288008800aa22aa2288008800aa22aa2288008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222222233330000222222223333000022222222333300002222222233330000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0afafafffff0f00a0afafafffff0f00a0afafafffff0f00a0afafafffff0f0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f03333f0f00000f0f03333f0f00000f0f03333f0f00000f0f03333f0f0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xbb33f8f0bb33f8f0bb33f8f0bb33f8f0bb33f8f0bb33f8f0bb33f8f0bb33f8f0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfaf2faf2f8f0f8f0faf2faf2f8f0f8f0faf2faf2f8f0f8f0faf2faf2f8f0f8f0
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x202f2f23333f0f00202f2f23333f0f00202f2f23333f0f00202f2f23333f0f0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa22aa22bb338800aa22aa22bb338800aa22aa22bb338800aa22aa22bb338800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa0afafafffff0f0aa0afafafffff0f0aa0afafafffff0f0aa0afafafffff0f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaa02faf2bb33f8f0aa02faf2bb33f8f0aa02faf2bb33f8f0aa02faf2bb33f8f0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (2, 6), (22, 6), (18, 16), (22, 20)]
def r1sG : List Nat := [0, 0, 2, 22, 18, 22]
def r2sG : List Nat := [4, 16, 6, 6, 16, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284114453508]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (48, 16), (32, 33), (48, 49)]
def r1sG : List Nat := [0, 1, 1, 48, 32, 48]
def r2sG : List Nat := [16, 17, 33, 16, 33, 49]
def mpG : Nat := 0x3f
def pool6G : List Nat := [52983522922512]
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
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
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

def isoMv_52 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (3, 11), (8, 24), (9, 11), (9, 25), (10, 11), (18, 16), (19, 17), (19, 27), (26, 24), (26, 27)]
def r1sG : List Nat := [0, 1, 3, 8, 9, 9, 10, 18, 19, 19, 26, 26]
def r2sG : List Nat := [16, 17, 11, 24, 11, 25, 11, 16, 17, 27, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972645126160]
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
  | 0, 0 => 0xc78336f80fc4030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7cb76faba54a74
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

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 33), (3, 11), (9, 11), (9, 41), (10, 11), (32, 33), (35, 33), (35, 43), (40, 41), (42, 43)]
def r1sG : List Nat := [1, 3, 9, 9, 10, 32, 35, 35, 40, 42]
def r2sG : List Nat := [33, 11, 11, 41, 11, 33, 33, 43, 41, 43]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [38633820201249]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831cb48cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa79ea5bff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (18, 16), (48, 16), (19, 17), (32, 33), (35, 33), (48, 49), (51, 49)]
def r1sG : List Nat := [0, 1, 1, 18, 48, 19, 32, 35, 48, 51]
def r2sG : List Nat := [16, 17, 33, 16, 16, 17, 33, 33, 49, 49]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc3cd03a9a4086d64758d1754213af5923682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000f000f000f0000a000a000a000a0000f0000000ff000f00000000f0000000f0000c000c000c000c5000500050005
  | 0, 1 => 0xf000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2158432174631543154432104
  | 5, 0, 0 => 0x32154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa03f8a98c7f4338aa159
  | 0, 1 => 0x2f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf13fff98c4f133b00019
  | 0, 1 => 0x3b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xafb7cc9ba79123ef9e9958d129c5ac2a22ab64c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (48, 16), (52, 20), (53, 21), (32, 33), (32, 36), (52, 36), (53, 37), (48, 49), (53, 49)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 48, 52, 53, 32, 32, 52, 53, 48, 53]
def r2sG : List Nat := [4, 16, 5, 17, 33, 16, 20, 21, 33, 36, 36, 37, 49, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 22
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddf679243ddddb893fd0f2582fcf1e7bb9c3d1acaec0632a3ba456bc0b9c778d239736108a77ec0a57701ec6ec6c2657a54b506e333f8abb813f58217f3ddc1e4c36882e21360edae12ff20cfc2f79f19622d1617b
  | 5, 0 => 0xd6ebbf24c718bdfcac23ff769f0353f58c308bbb8ae29d8277ec0a576f7e33ba531db19e4e565e094b506e334757feec43ca2f9142547b2634e74be6218c6610
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00033000000000000c000c000c000c22002200220022cc00cc000000033000000330000440044004400443000300030003
  | 0, 1 => 0xcc00880000000320032000000000000cc000000cf200320032003204000400040006200220033003300000000cc00ce2002200000000
  | 0, 2 => 0xcc008800cc008b3003300300030cc00cc0088008b3003000330030c800c800c000c11001100000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x788a44115094189c541142941948d4291a941b0ad4114894130a94188ab4188aa4118a84115494189004398a44188204
  | 4, 0, 1 => 0x1900d418a254188b041950d41100941942d4
  | 5, 0, 0 => 0xc44020c46291403115080188a141d445228c4c291403291a87188a4500c4522506229140229128018985498c45228c452354622912a3908a45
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
  | 0, 0 => 0xff83ce0b30289cff83ce05d8d33f
  | 0, 1 => 0xf382cc00c7ecdc4c8e89f007e880
  | 0, 2 => 0xf3f3fe0fff3ce0b301760
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeb0003b1799cfc430ea198f13a
  | 0, 1 => 0xe443f103c57fdd008b9ff03bf910
  | 0, 2 => 0xe7fbfd5fe73eefff54600
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 4 => 16
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd6ebbf24cb260c72c0e29857b3399fb6ac23ff769f0353f5937325b581033d7c600260f0531db19e50a540c04757feec447c45c440f5afb83fdbe76030c22fcb
  | 5, 0 => 0xefae9e0ce28df28ba9f456bea7355e989c09c6a7327f83aa15d5e500
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc198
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := (range_split z4_0 z4_16)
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

theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 16, 18)] (by decide +kernel) (by decide +kernel) low_52

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (2, 6), (3, 7), (3, 11), (22, 6), (23, 7), (8, 12), (8, 24), (9, 11), (9, 13), (9, 25), (10, 11), (10, 14), (30, 14), (18, 16), (19, 17), (19, 27), (22, 20), (23, 21), (23, 31), (26, 24), (26, 27), (30, 28), (30, 31)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 3, 3, 22, 23, 8, 8, 9, 9, 9, 10, 10, 30, 18, 19, 19, 22, 23, 23, 26, 26, 30, 30]
def r2sG : List Nat := [4, 16, 5, 17, 6, 7, 11, 6, 7, 12, 24, 11, 13, 25, 11, 14, 14, 16, 17, 27, 20, 21, 31, 24, 27, 28, 31]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [25387937825796]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 3
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x42d60cbd39988b8a216e4565
  | 5, 0 => 0xb41bdfa3add06527aade5e7092b4184b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000fffffffff0f0ccccccccffff0000f0f0f0f0aa00aa0033333333
  | 0, 1 => 0xff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x241645341432104
  | 5, 0, 0 => 0x824765032414538475382705
  | 6, 0, 0 => 0x382475
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd872d8003f9ffff80c07ffc1f0ffe03019c40600001c000003e0f
  | 0, 1 => 0x781fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad8f2d80076fd7ffdbdfd49c9f0ffc48159c64ed6a43c202b6360f
  | 0, 1 => 0x7c9fe40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
  | 4 => 3
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe85616cc7170eb503d79538b
  | 5, 0 => 0x7dae4e12599be9b25051d66b1f16380d14e17f6b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18010100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0x88
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_43

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (2, 6), (3, 7), (22, 6), (23, 7), (18, 16), (48, 16), (19, 17), (22, 20), (52, 20), (23, 21), (53, 21), (32, 33), (32, 36), (35, 33), (34, 38), (35, 39), (52, 36), (53, 37), (54, 38), (55, 39), (48, 49), (51, 49), (53, 49)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 3, 22, 23, 18, 48, 19, 22, 52, 23, 53, 32, 32, 35, 34, 35, 52, 53, 54, 55, 48, 51, 53]
def r2sG : List Nat := [4, 16, 5, 17, 33, 6, 7, 6, 7, 16, 16, 17, 20, 20, 21, 21, 33, 36, 33, 38, 39, 36, 37, 38, 39, 49, 49, 49]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [60710285739012]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 5
  | 5 => 71
  | 6 => 111
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbbe5e61be386db4939fca49938596a44a973ae6
  | 5, 0 => 0xf75bdc30f6bcca24e17ca09de1626cf8dcab91a3db802bbadb65f815db344f6eda84f07fd838a783d406fb6cd3ecc7c7d23f625cd2252eb7cff53c47c6123ee7c4a3b220bf27bb54bb2aef8cb511d02cb3d7163ab3529809b3386464a453998aa43965e5a1aa6abc9d4560a49d2f6ac697ff294e97286cc6967dce4c945a99ae8a4af61485b91d1680587cbb7de3d0bc73c675236f616b0b641ab4a75d5876705d5546bd5d3b131858afd57c58a46059518c533e5121a7004384ebff3fe1672a3fc733853e4624383d0d2ec63b7c5d12356a32e527c8ad6622b257691f0485c91e5e82d0161585b914aae8071403c47b10773ac50ea3f9a00ddbac0309fd1954
  | 5, 1 => 0xfe31964dfbcf5286fbc0e648fba6b2a3f96e662cf8086da2f7ee39fd
  | 6, 0 => 0x84f7d11f8322b60d82112b268092c7077e5f419b7e36a1b87dc654b37dac210e7be4219c7a7e291279ebcb4579d197a0783eeb3e7824b79974e14ff774c71c52742a57f46f149ea96eb2bb816e98fec86adaf0ae691c5f1e68c866b263f25c0d602887c15f214d135df5e72a5a3bd4ed59d128af59a155e65990c8e256baafed567cb6dc54b51dcc5246f9234e181c2547bc2be140c6c3393c61b92137b848e4379e153f35c8537930d5817d26c954fa1fd54fb91e286fb21bda94ab19b85bdb190dbd61186a9eb3180b7bd416ea88c315704800155351c313a671bc12c3ee3b12bc9db9128b312f1028c99f0ffabc5e05c2aad8044a20d5026fef6e00d5415c
  | 6, 1 => 0xf8c743faf23c6a10f1f15a20f0447a19ecb5009bec090fb3eac79de7e9d907e1e9a5e9c5e96a037fe9576554e55b1352e540dfaddfcb022dd3461684d32be2dfd071de20ce7d3e72c5933e73c257229ac1bbf05bbe98f3a0be4f6e8cbe0c4c27bdf21882bc5f6c20bc45387bb9c2216cace8e794ac2e5e41a542467ea52812d9a0dd3c669dc1d6c89adb30cf990c61559553dd50941ee1eb91225c2090217cb18ffb421a8fd40b788c5f2bff8c44f85a8b0cbb428ae39ac5856379f1
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67bef1a836ba2e045497e340d8963660d167d0cec255bbd1f4408207973ed5279027b801ee236d2b7b2352f7d61249c6e80ed4e76f0322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fff00ff00000000dd00dd00cc00cc0000ff000000ffff0000000000fff000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xcc00dd00cc00dd00000000ff00aa050005000f000ff000f0000000f0fa00fa00fa00f0aa005500aa005522002200330033ff000000ff0000
  | 0, 2 => 0xff00aa00000000fa00fa00fa00faaa00aa00ff00aa00000000ff00fff500f500f500f505000500050005aa00ff00aa00ff0000aa000000aa
  | 0, 3 => 0xff00ff00fa00fafa00fa00000000ff00ff000000ff0000ff0000000000000000ff0000aa00aa00000000aa000000aa000000005500000055
  | 0, 4 => 0xfa00fa00f000f0cc00cc00cc00fff500f000f500f0aa00aa00ff00fff000f000ff00f0000000000000ffff00ff00ff0000ff000000000000
  | 0, 5 => 0xaa00aa00af00af55005500550055aa00aa000000aaaa00aa00a000a0aa00aa00aa00fffa00fa00fa0000a000f000a000f055005500500050
  | 0, 6 => 0xff00ff00aa00aaaa00aa00aa000055005500ff00ffff00ff0000005555005500550000f500f500f000f0ff00f000ff00f0ff00fa00000000
  | 0, 7 => 0xff00ff00f000f0ff000000f00000f000ff00f000fffa00f000fa00f0ff00aa00ff00aa55005500000000ff00fa00ff00fafa000000fa0000
  | 0, 8 => 0xff00f000f000f000000f0000000fff00ff00ff00f0000000000f000f55000000550000ff00aa00ff0000ff00ff00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0808a40c2010940c2028740c08284406080804
  | 5, 0, 0 => 0x404d0428a74101007144020268da86026838450c0809930a5c416040540800e10a2880404a9450c2098124a0030804150302024482861008780510080801ca184020235430c02002286102c1015
  | 5, 0, 1 => 0xc2010156a1842a0405430100a4228610080a85109c10128a19382021143080498028610940805100520728a080a4085143084604029d0404d045400808044a8501604054f883c080a8802683945
  | 5, 0, 2 => 0xc2190202a19888260558082c080a8610080af50c212815ca5c401001d4b82020022884004d075400809a08a201012451430202482286100809550c080ad08a58101085143130404228604056045
  | 5, 0, 3 => 0xc0570708a19cb804055b8802683ab70404d04542800800ea18401481d43020290229d100809a5108c08028a210270405430802d83a860405b0450c200b50ea181016a115a080404028610080b35
  | 5, 0, 4 => 0x19db80405431e0404228802b83945040570428a19d81321d430802e83a860405d045
  | 6, 0, 0 => 0x184130405508610080b6610581010051800610080ac50cc440202b980062c0808450c581010011833d040400460c0808008418308040488060c20b0202498302020021c60c21e02020183082c0808464218402026983082c080996
  | 6, 0, 1 => 0x1840202d9400610080b551008080286d9088400808060c20b0202519888040401460cc410100118308400400760c8010100118017100808050c20b0202698008400809a5001840202494308040401260c21f02020180082c080945
  | 6, 0, 2 => 0x7e1840202b18308040404260c20b1e04058e86100808060cec40202658341100809a60c201015c118037100809a58018402020180214008080500184020291430804040226421841604059f8610080ae60cc44020269833b10080ae6
  | 6, 0, 3 => 0x7e20101005183082ce01016762010100519f8604040046001841e04054008040571450cec401001d833b040400460019d820265400610080ba500184015c1d4006040570450c200805c1d8302020170466e18401001d9b8604040046
  | 6, 0, 4 => 0x808008514006020038457e184020269833b100809a63e18402020183087a08080610080800851830870080806765c40202018302024400460c200800e1183080200c8760c0808032118f86105810160c213820269830804040436
  | 6, 0, 5 => 0xc0808008518308040401b60d0440202018308040574260020101345143080404045688184020201908610080ae60018401341d40060404d0450c20080341d83020200d0460c20101006183080404d0460c210160405800802003945
  | 6, 0, 6 => 0x339100808060cec41604058006109c10150c21382020183082c080ae63a1810100118339105810160d1840202019088040401467e2100202019b86105810164218401001d90860404004600201014851430802003946
  | 7, 0, 0 => 0x6e1840202018331100808060c2100202018006105810150c20b0202019086100808060c2010100518006100809a50c2010100698008040401450018401001d4006040400450c2010100118308040401967e184020201833b10080806
  | 7, 0, 1 => 0x1840202b94308040402e6
  | 8, 0, 0 => 0x610080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x61f0e7ffffa4007bf7fe001f007ffe0a47f9e0f18059c5be0d54c95c
  | 0, 1 => 0x59f5be30005bdc20b0e7f9e0a000df4f980d4bc923840801ffe0ff80
  | 0, 2 => 0xff4a400df4f9dcd54dbdc0005bffbebf7a320b0623d5fc97f014005c
  | 0, 3 => 0xffffddcdf4a000fffa47f01f00000005b80d548000d40c90000b0023
  | 0, 4 => 0xdf4f18059c5bffbe0f780d54dbff9e0fb80000007ffffff80fe0a400
  | 0, 5 => 0xd54cb7f2ab36a3d54805cd54c100d54c97fdf4f980940c1002ab3480
  | 0, 6 => 0xfffed5cd54c9002ab7ffffffa4232ab3680bebf580fe0ff80ff4a400
  | 0, 7 => 0xffff580fe0f5809fff1ffde0f980ff4ffdc2ab2400ff4ffdcde0f980
  | 0, 8 => 0xfe0f58001f007ffffff800000a7f2a03680ff4ff80fffffdc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe050e1afff00101ba01e01ff01f5e0001e51faf1e519801e0f55c95c
  | 0, 1 => 0x1ba01e1000ff4e0000e0a1fa01e5ffff9fdeaac8a9e45fe1fe00fe0a
  | 0, 2 => 0xf550010ffff9fdf55ff5e000ffef1faf7e70000602fffc9fd1550154
  | 0, 3 => 0xffff9fdfff0010fff01f51ff0010000fe0af550010e00c8080aa00a1
  | 0, 4 => 0xffff1f519801e51faf7e7f55ffff1faffef00001e5ffffe1ae000000
  | 0, 5 => 0xf55cf5e0aa36a3f550154f55c154f55c9fdffff8181fac1e50aa30a1
  | 0, 6 => 0xfffc95cf55c8180aaffeffff00b10aa36021faf1e5ffaffeffff0010
  | 0, 7 => 0xffff1f5e00f0001fff1f5ffaf9edf55ff5e0aa0000fffffffe00f808
  | 0, 8 => 0xffaf1e50050010fffffff0000e0a0003602f55fe1afffff5e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 71 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 71 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 71 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 71 then wireAt i else 0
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
  | 4 => 2
  | 5 => 198
  | 6 => 258
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x97eaa0bc1b28c131
  | 5, 0 => 0x5267369a4b7a95a34aa7bd6e4a254feb49a574a348660047461d6d3b449daf36433fe4fd418c2a6840cbe546408207973f56d2733cc4043f3afc6b2f35c85379358ac37b32cc3f33303359372e06b6102db5ea3b2b75c57929bbdf9d29a1abf827c6322d27b801ee2632d88025dff1a225b22e892592381324e88b31236d2b7b2352f7d621c92a14212d2dfb1e20f8d91bfdc43b1ba3a2621a8f18631a668d3b19a9975a192493dd19137230190dbd6116ea88c31635af2f1437f7bc1388b30410f1d9f410d7a64f109eab7a0fbb1d040f31ae2c0c8ccfdc0bc98e2a093b95310584d8d304a07b450329e49802e86bd0013a0260011fcebb003b712d00345c9e
  | 5, 1 => 0xa5db73dda504b680a4ea82dba1cf9611a177e6efa09fac68a06734049d5f94499b2c89f19ae88d339ae2d86498bfa3c697e340d89742a06b969801f1966c73ef955dce0794cf060b9474cd5392dd96539278e870906b9b188e69d4458d0a25ee8c46f3438b84e32f8567ef5184bd50d783727d13829a1c39810481b68102e53980f75d147f91648a7f8be3bb7eff06bd7ee4d3187e5f419b7a7e29127853ed68782572426f96465b6f7b9eb06d6cc14569f70b3364a68efe630922a261893be7609cce72606cdd6f604d119b601e2a465ee3bd155df5e72a5da0ed965b8ff2545b22da4b5a8b1dd95a56301159c85944595aa6a7579ceba0567cb6dc52816a3f
  | 5, 2 => 0xfb901ab8f9c06dbff99fafe6f7251d9cf7049598f4e43a9bf2da4729f2c01384f2b1d16ff1f15a20f150f6e8f0718f88eec746bdee4df697eda75cbcec26b915ec0c8570ea623ca5ea5fdeefea0ed511e9e6352ee903e7d9e793b512e62dbc88e615087ce5fad4d7e59b5ebbe5812b16dfcb022dde77f698d8ef86edd851d1dfd6f873abd68a38cfd4cf0666d0677425cfa1ef83cad0e089c9a57aa0c92a959fc8e457c9c7be11c7c7004502c6f77f9cc5cdbcc3c51b144fc31f879fc30553fac281578ac22c4a52c0912a16c064b142bf0963b6bdb09598bd7bb019bbc0772cb59fecddb09d91b9af580819ad9b40c6abb943fba7201246a5f077dea5e2e6eb
  | 5, 3 => 0xfe81e113fdb93c9ffd31d626fc6186b5fc534415fbe9862b
  | 6, 0 => 0x3660e9cf362910ed341dbe9632abd2bd326207383135faf831010f7f2f7892332e91394b2c7c9cd62afc17e62aa13bac2a78abc3288066f32866334e284bd6bb28232861277a71f026f831bc25dd97ca25cd91e9251c74f3232f9b7d231567d821ce839f2182bb76216887d11ca84b1a1ca1fe751b3fc8261b3338d0185a3515183709d61760dd5a175d026016175111156d8568153da8bc14a6b23413e822e713d1ffbe13c0a5611249c6e8120c36ea10aca41e1085cab80fe011240e9757710e50dca60dced23308c0a3210835f194066ea6de054f4b9b03de45710392d44e02faf5b502e5261e01e5f4470174c22d00dc434200d1709f00804d2600513693
  | 6, 1 => 0x731eda2872c2b7ec6fbbb0286edab9be6ed249926ec086196ebff4bb6e9c74856ddf7d246cf22bba6ce40a3a6c6c579d6c5436476beba3996b56a6106b454bb3688ac3ec68111a2b67933ec466643a24663d22966553873964ee17b563cc237f63a4733163069edd62457c0660769a716021dc625f12804e5c4907235acf0d6c5a37d1f357227ddb568436f9566a035455bbd1f4557e41f654cfd6d554cd250053a251f453083dc5511544f24f3d47dc4dd5ab314ae1062c49a9e39047cf14f8479e5ac54595430f446534ef43e86308416dcc4a3f1df3553e9797923e5066413d22f5d73d08c2323c7becc63c111c863c031f573bdaaa4539f23b4436a95e29
  | 6, 2 => 0xab07f9e6aa84bb06a974081ba912d827a82ef62ba6bd2373a6a2efcea5e2e6eba3c9ec13a3bd1d10a3330130a2103d09a13b89999cf67c509b499c499adf2fac997e9dea996aad23970843d39661eed395f8d0d39553c75a954c8cce9400931893679564928aab7391f62c1390aa02728f1cbef18f028b4c8dfb50e08d251d198bef95da8a68fb878a3b60988885b5d1886248c087e8588e869f6fdc863cd9078603f16f84d010b883afbdd082cb60428202ddc981ac4a31811e803b80acfaac802b286e7fb17ead7df95a5e7cd87af27cb261947c89c1b17a847ae57a374195792c266a78d1490b77e734e4755002997409845b73a322927399131573259031
  | 6, 3 => 0xff793b59ff1c5b1cfc6a46dffab4a6aefa943a71fa7716b0f7197b69f5231009f0ed9ce9f05af2a0eff69d78eda75e71ece08e9debabc705eb919360e5da9ff9e350cf1be25e28a0e114841ce0ba0062dfe6ef12deffb08ede1e2226dd1e0fa6db8af949d891550bd887ca38d4f725afd3806238cf4fe8d5cafa4c56ca21c25cc8f59dbdc635aae5c53e9485c5095a34c4a0223fc404e3aec3d1ff8fc3cd90dec224e873c1ead472c1d0a0cdc1975700c16b656ac0f8fbd4c0aa4293bfb70f65bf413fccbeb41838bde63789bb2ae187b9f07456b8d0b775b4d44326b437223bb1990b34b1452999b0f20223aff00714aeadde77ac3a71beac319b0dab525bfc
  | 6, 4 => 0xfffe8025ffc7e226
  | 7, 0 => 0xf150752eede69525d8f9f269d1cd36f1bf98b147aaf62263a5e2e6eba5a556eda3f876e69661eed382092a6e6e21827544608fe22932dee32659db2811927a610893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2898040281200805a020900b4081201488824020203880400070818484120164990402510088060062900a44c02010000000500324804220710080002103001802060603880414071008000000100014206060288050260100b000e2012081c402c93008040000001b00062016001440241028804000000034002201
  | 1 => 0xc91030010a2020032040400608808000610100192202000284040040080800c0101001022020003840400628808000210100082202810388050203100a040a2016481c402c90188059205100a040220164804402c130080404031008080a20164180402811048048264900848c0201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40
  | 5, 0 => 0x3572d65544c21524503d03c138d3012ca049207185103081
  | 5, 1 => 0x3514d30587de7593083c104171b04801a10304d1534d960e
  | 5, 2 => 0x78016590f0524c83c18c14608814415d17d23e13e01454ce
  | 5, 3 => 0x70e34170a0500510411d94130503cb8c59910581d6755302
  | 5, 4 => 0x4c14c19974410533c70681032d26609e304b0553cf06628c
  | 5, 5 => 0x4c14da7d096458f06e64132db0badd681780aa99640513c1
  | 5, 6 => 0x70105a04f
  | 6, 0 => 0x653db0153df52c5db6071175301d3143366fcb1bf03c116f
  | 6, 1 => 0xbcc4c54cc3f0041cfbdf8db017217ac81e36e78d8fd32bef
  | 6, 2 => 0xd05e36cb24c1c93eb6041ef0e34434c81d05e36141074159
  | 6, 3 => 0xbc1678c764cc4c5df41732c5330df0153301db94c5bd0072
  | 6, 4 => 0xd194cf14530c2f2d2fd05bc5330db0041d53041ef0170d32
  | 6, 5 => 0xcb44cccb8d8cd853c532fbf04cc178bd34c5c81041e36e01
  | 6, 6 => 0xcf24c5c3bd2fd78d8ccb4045ebb041e93141bc5145141d0c
  | 6, 7 => 0x2cbe70170e45041c93438d93bf6d93174070f05432dc1bf0
  | 6, 8 => 0xcf0
  | 7, 0 => 0xc14c30c30c30c14530c30c305
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 71 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 71 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 111 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 111 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (1, 33), (3, 11), (8, 24), (9, 11), (9, 25), (9, 41), (10, 11), (18, 16), (48, 16), (19, 17), (19, 27), (26, 24), (56, 24), (26, 27), (32, 33), (35, 33), (35, 43), (40, 41), (42, 43), (48, 49), (51, 49), (51, 59), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 1, 1, 3, 8, 9, 9, 9, 10, 18, 48, 19, 19, 26, 56, 26, 32, 35, 35, 40, 42, 48, 51, 51, 56, 58]
def r2sG : List Nat := [16, 17, 33, 11, 24, 11, 25, 41, 11, 16, 16, 17, 27, 24, 24, 27, 33, 33, 43, 41, 43, 49, 49, 59, 57, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 23
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeea14fe7dbab9ad7d6230240cc8bfbfbc2ac5724c1f2c1f0bb78fa15a576a76f9bdfa12a90ee077c8663251d826ea7446f4330c9625468be56fbfe8644c40fa438685b0e37bc70d831a80ded2f47939724c6bbc81c2b91e00e9098fe
  | 6, 0 => 0xe4fac21bcf7e460ec5e73fc9bc5f363eaec74b75a967b5099d544d899374a8b27d6da2186ecbae435bafac8c15a71cec104786800d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f0000505050505050505303030303030303f0f0c0c0f0f0c0cf000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a00000000f0f0f0f
  | 0, 1 => 0xf050f050f050f05f0f0f0f0f0f0000000000000000f0f000000003030303a0a0a0a080808080000f0f00000f0ff0f0f0f0f0f0c0cf0f0f0f00000000
  | 0, 2 => 0xf0f0a0a0f0f0a0ae0e0e0e0e0e0e0ef0f0f0f0a0a0a0a000030300000303f0f0f0f0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c4652c0620a95031062b038c46541de232a0831195c8184aa81882d51882a029c620b15071896a8184aa538c4602a503105507198aa4188205
  | 5, 0, 1 => 0x40e312d5301882ae40c465740620aba431055077882a7184a05
  | 6, 0, 0 => 0x20620a940838c465040e31055071882660208310550438c416820e3105a4838c416450e3105807188205020e309540e40c415720e31059071cc416
  | 7, 0, 0 => 0x838c415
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
  | 0, 0 => 0xf83f80339e7114a513dff6ff08c6387c2d6bb0831863b800bbff
  | 0, 1 => 0xce79fc7fffe0000007fc0000f731860201f01ffffffc23ff4400
  | 0, 2 => 0x3e6feeeb5aefbbff5cee02403dfffff08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83f94c0066115adbb5ff4ff7be73c7e2949128ffe67b800ff7b
  | 0, 1 => 0xe73dfe7fffed700004a0006e53ffe46b01f01acfffffffff0084
  | 0, 2 => 0x3ffffffffe67bbff99ee02c0213ff91ac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 50
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb749747f0dd32cceff65784ee28bf84ec490353e6e9e5f1e3c4be77e1adeda6e13f0746dff08f5cddc13115dc0335c6d2ad4b35cc317199c62be9b5c29a6b54b82ab85eab7a7700ab56daf5a828d88c9aa99d8697b8a17595da5ee891a276058e23c4498c4358a38b2f279a795292f676ae970975706a757523644f6b7ed9ce670f24d1670c46a465ac2a84641c84cb5fa284fe518fca9749ce25c847f8c45238c9eb163527c71d30d8cffe220bc5661a4c688b12948b9b125a48770f0260ba06d40f8c00190844
  | 6, 0 => 0xff8168a2ff13f26aebb17d13df9b2bafdd329d31d55e7994bc640ccdbb341e12b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf33d5622630f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x411020a10202102c51020e102061020000000001c9102000028510200003
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa08394288045172a4029585716543210
  | 5, 1 => 0x47244b2a5063494851
  | 6, 0 => 0x2220024022520222552422
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (8, 12), (8, 24), (9, 13), (9, 25), (9, 41), (48, 16), (52, 20), (53, 21), (56, 24), (60, 28), (32, 33), (32, 36), (52, 36), (53, 37), (40, 41), (40, 44), (60, 44), (48, 49), (53, 49), (53, 61), (56, 57), (60, 61)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 8, 8, 9, 9, 9, 48, 52, 53, 56, 60, 32, 32, 52, 53, 40, 40, 60, 48, 53, 53, 56, 60]
def r2sG : List Nat := [4, 16, 5, 17, 33, 12, 24, 13, 25, 41, 16, 20, 21, 24, 28, 33, 36, 36, 37, 41, 44, 44, 49, 49, 61, 57, 61]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 15
  | 5 => 186
  | 6 => 176
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7a2b905f6cc1d38f19b8fd7e98767a4de40b583cf4e3a68b12dcaeab0cf1a3298e52c046abcae674e589094363cd594332e6eef32cfbe3730acd423
  | 5, 0 => 0x5204394e50b2909e4c9894ee4b1e70404a386d4848d4e174485a1a0e47a73aa5473a057146a942db45816c3d44afdd2a44512c72426b12b741392adb40da7a233fb019483d06ba2c3b5baf0f3a24ad3d38a1b82a35faff69356230193204584e2f0a51d72990e1892303157422a464bc229bab08228ca40f2175b3462117028e1fd7d4421fca8cc31dfaa27619bf0801163a46dc157cdd57147b1109147a7c80123c07f611fa35e41175b3f610c8f0140ffede490fac7ac70dd7dab00b72bceb0b48de8b0aa9e3ee0aa129480a5bfb470a4278900a105bd40984487508b46d510738452904efd41f03f026fd03310257031b255302c3bc5001b9a23c0186dbfb
  | 5, 1 => 0xb2cd8ad6b2417777b1515941af589e78abe1ec29ab7def33a7517496a73879aea6a69fb5a4353d8fa0a3c0b7a0333f5ca00122a09fa271e89dd7303d9ba60e37992c8d16981afb0297e650a697bc4a4a9498538f9439a2d793aeb5c09308a443930680638fd87eb58dabd6c28c3c365d8c1e74948a7c6c017fb209967f81ee867e4549697deab7867dab303e7d5789437c3a44947a661b097854c7627766822177618b327549ea967517cdda74b91d227184bf0370f59bda70d8fffb7018cce76cbbb0a86c2f9d496b66b77c68d008a6687157ee65dc3b155dfdb1e55d9b48db5d392ae15d20e2f25a90a01e5948bc22581f779e5758fe555507004654a84f8e
  | 5, 2 => 0xfc7626e0face2749fa556b67f902ff5cf8d61bd8f7ec70c8f74a8e9bf705609af4eff3a7f4405b34f3856308ef91df7beec1b847ee30414eed675b81ec9530f8e8004a91e7d63d54e6cf64a1e670b3e9e5a4ab38e4e2820be3e339b9e3db9710de2e4f85ddabf7d1dc421de3dc3b44cedc2087f0db4da194db463241dac18e35d86beb13d7dfd7b4d61ed399d404dd53d3af844cd24e108bd2325d4bcd167fabcc9300e6cb21115cc9289dfbc855b79fc7c9a440c6242583c5981224c3b5c344c332f24ac211bf7fc124a9eebe9b0d30bceb6fdabc60b320bbfaae96b6f2a2c2b581ab2db4e04cb4
  | 6, 0 => 0x5b9ff6d759e07bb9595dcf5f5842d63c57c8972c5791265b56955d3e5636ac8655796df954a275ab535cd48d4c65983e4c06e7864b29f2c94a9ddf6a4a751f1f49ca4845499f19ae494068f64798b62944099ede43bf601d438ca306437d8b7f43008fa741b0659940a3b3863e0a75e93bfb07063b801f0538481177382d598f37bbfe183537f89934421b7c332976b231a0703c31961e903159427d2e2278742de2902e2dc3c7bc2d3836de2c9b71eb2c3cc13329aa03b125a9ce35256e45e72329fa6322a464bc21232dd1195f74301886e8891698f794163e719b163a46dc121598db0fac7ac70f85a7b30e1f189908f8b390072d9afa04d400840182928b
  | 6, 1 => 0xb8d7d2d6b79a6cebb750cc4db70e598cb6ac893fb67a6c83b61bbbcbb3a11441b274eaffb0b46aecabd57362aa120ff1a7305970a6e0c42ea6821376a5e25b979ed5c823995ce72299574d2198c15e1497d046989744333993fad9e9928b072691ef97289062c41f8caa87f38b84ec7a8b7f2d76856ec4e784c46055848fb5f98268ca7381d6f8c0817645f38141b8e27f346c797e60a3d17d0dd7437c198fe07aa3c0637a1ea62279bff56a7276daf2704f405f70235e056ff442736cb46a0c6b3e973e6aaa787e6a00ee966877815a67f9105866096fec651a294264c593d5638a2493630d28bb61c1332d5ee01e1c5e540abd5d5700715cc2323a5cb0fdbf
  | 6, 2 => 0xfffcab18fc3f9204f908b37af74a8e9bf71871dff6b9c127f68c5e80f62dadc8f3ab496ff34c98b7f256cf10f24fe464f22bfdbbf21735f1f0f73589f09884d1ee30414eed04c123e7ad1545e72101e6e702f0b4e5bee527e5537acfe2065f60e1c2782ee14ab7a0dff51e1cdf966d64de4e3a7fdc166af8d8d4ca31d857ce59d7f91da1d71af2a0d5faf238d59c4180d378c9f4d1df93b0d1191397cf0e756bcd133ccaccb48c12cab9a254ca4243edc208d707c1ca31ebc13e1e8cbe2129a2
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccc9e836fc57e2f84c50133acc2a4578bb9bca21da323d1d6938a2981788d0285782e51cd6921a5eb66c80b75433ec291390efd9136487f011acbddc71944d73e03425ce7
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccf0303030303030308808880888088808000000033333333cccccccc000000033330000333300008808880888008800303030303030303
  | 0, 1 => 0x8888888844444447333303033333030cccc00000000cccd1311131113111318808880800000003300330033003300c0c00c0cc0c00c0e222222222222222
  | 0, 2 => 0x4444444444444445111111133333333cc00cc00cccccc0333322220000000084848484848484870303030030303030000cccccccc0002222111122221111
  | 0, 3 => 0xcc00cc00ccccccce222222233333333cc0ccc0ccc0ccc0d111111111110000cccc000000000002222222200000000ccccccccc0c0c0c3030303000000000
  | 0, 4 => 0xcc44cc44cc00cc03303330033033300cc00cc00cc88cc8a222222222223333cc44cc44cc44cc473003333330033004444444400000003333323200000000
  | 0, 5 => 0xc0c0c0f030303000003030c4c4c0c0c4c4c0c33332222333322228888000088880002222222223232323cc00cc0ccc00cc0c000000033332222
  | 0, 6 => 0xcc00ccc0cc00ccc3302330233023302c0c00000c0c00003030000033330000c040c040c040c040000333333333333cccccccccccc0002222222222220000
  | 0, 7 => 0xcc00cccccc00cccf333000033333030000044440000444622222222020202000000c0c00000c0f311330033113300cccccccc0000cccc000333300000000
  | 0, 8 => 0xcc00cc00cc0ccc0f2323232323232328080808080808083310331033103310cc440000cc4400022223232222232328080c0c08080c0c3333333300003030
  | 0, 9 => 0xcc44cc4400000000000111133333333cc0ccc0c00000003303330333003300c0c0c0c0ccccc0c0101010101010101880088008888888b333030333330000
  | 0, 10 => 0xc0c0ccccc0c0cccc0003030000030304444444440404043333333322222222cccc8888cccc0003333222222222222cc0c0000cc0c0000000000022222222
  | 0, 11 => 0xc000c0c0c000c0c33003333333333338888cccc8888cccc000222200002222cc04cc04cc04cc07333333333333030cc000000cccc0003300333300000000
  | 0, 12 => 0xcc00cc00ccc0ccc2222222233332222880088888800888b33300003333333300000000cccc0000000000011111111888888880000888b333000022220000
  | 0, 13 => 0x88888888c8c8c8c8000000000003333c000c000c0c0c0c3300332233003322cccccccc00004447300330033003333ccccc0c000000003300330033113311
  | 0, 14 => 0xcccccccc888800032323030323230304040404040404043232000032320000080808080808080b03030303333333300000000c0c0c0c3300331133003311
  | 0, 15 => 0x4444000044440003232323222222222ccccc0c0c0c0c0c3232222232322222ccccc0c0cccc0003333202033332020cccc0000c0c00000303030300000000
  | 1, 0 => 0xccccccccc0c00003333333333332222ccccccccc8c8c8cb232323200000000c8c8c8c8c0c0c0c33333333202020200c0c00000c0c0003333323233333232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3020a134020a120840a0608114030a06104020a060f4030e020540305000740205000440d0a0608403020c00403020b004030a09084030605074020605044030201004
  | 5, 0, 0 => 0x3020a0624503022317005030a062107503220608075020a06210450a0617070450a08000704520020a06085021f061e045030e021d08503020a061c50e1b0a061a519020a1817503020a1600502150608045140a0608075
  | 5, 0, 1 => 0x30206054020a061e1a5020a18082f5030a2e08075020a061a045021b0a0616503020a2d0852c0a062b04503020a062a5021b0a1a00503022906085020a06082850302270621503020a061e50302260800502250608045
  | 5, 0, 2 => 0x3023a06175390a060838503370608075030236080050e0a35080450a061e07045030a063408503020633175020a061a3250a061a07045030a061e075020a061e04519020a181a5311b0a063050323060807502230608045
  | 5, 0, 3 => 0x3021d1700519020a183c50302440617503024306175030a0642075030a08410750a063408045400a0608075023f06080453e0a0608045030a062b3d5030a063c075020a063c045030a35083b5030a0630075020a0630045
  | 5, 0, 4 => 0x14020a0617514020a0800503024d08005031d0608075021d060804503024c0608503020a4b08503020a454a503020805005031f06080753f0608070450206084904503480a0608503024706085030a4645075020a4645045
  | 5, 0, 5 => 0x30a57085650302270608503020a06555540a061a075531b0a061a552020a061a503025108005020a061e50503024f0617503020a21005030a1700075020a170004503021d1a005020a4b08045020a06084e51f060807045
  | 5, 0, 6 => 0x5a1b0a06085030a0616075190a1808075020a0616045030a1a00075020a1a00045030259060850358060807503020a2d1750302260608503020a1e00514020a061a5030223080052c140a062b503025806085032c0a2b005
  | 5, 0, 7 => 0x3023f0617503023f0800503025e0608503020a3c00503020a30005030a065d5c51b0a061a07514020a062b502590608045030e0a35175020a1e000450302230621503230617075022306170450003020500403025b06085
  | 5, 0, 8 => 0x3020a0666503021f0617503021f08005033f0617075033f0800075030e0a351a5020a061a635021b0a063c503023a06085021b0a0630503060865075640a0608635020a061a625030a066107502600a061a503065f08075
  | 5, 0, 9 => 0x36c060807539020a061a5020a0666045021f06170456b020a06085021f0800045311b0a06175311b0a0800503480a0800503021d0617503026a0608503023f061a569020a061a5030268060850302430608502670608045
  | 5, 0, 10 => 0x3021d061a5390a061a0750302150608514020a0608503024d060850302700608554020a1a00503021f061a5031d0800075021d0800045033f061a075020a066f0451b0a06086e503024c08005531b0a0608502066d08045
  | 5, 0, 11 => 0x3022706175021f061a04503025106085020a720871503024f06085311b0a061a503020a0621503022206085310a060832503021f061e5
  | 6, 0, 0 => 0x3020a760608600020a061e04503020a081700603020a0617756030a06080756600030a061a075030e020a3508600020a061a04503020a06170060003020a061e503020a7406086000302230608503020a080073603020a061a07603020a06351a600032c0a062b5
  | 6, 0, 1 => 0x3103020a0800603020a06172160003023f060850302790a0608603020a080078603020a061a0060003020a063c5030a0618080760003020a06305020a061808046020a06080450654030a060807654020a06080460352020a0608600030e0a350857703020a06086
  | 6, 0, 2 => 0x3021f06085030a060845076020a06084504600033f060807503020a061704603020a06086e6030e020a0617603020a0800046030e020a080060003020a4645503020a081a0060353020a06086037a020a060860314020a060863103020a0617603023f0608076
  | 6, 0, 3 => 0x3020a082b00600311b0a0608503020a065d08603020a7c060863103020a061a6037b020a06086031b0a0608076021b0a06080460003021d0608503020a0608386021b0a06081a6032c0a06080762c020a06080461903020a061761903020a0800631021b0a06086
  | 6, 0, 4 => 0x3020a06086261903020a061a60054020a061a503020a06087f6030a06080738603020a06082f603020a7e060860302600a0608603020a061a046030e020a061a60003020a1700503020a460617603020a460800619021b0a0608600021f0608045037d020a06086
  | 6, 0, 5 => 0x3103020a063068203020a060860369020a060860003020a1a00503020a570608603020a46061a603020a06083d6020a060807046030a0608075c6030a063508076020a06350804603020a060863603020a08008160380020a0608603020a061e046030a065d08076
  | 6, 0, 6 => 0x39030a060807603020a46062b603020a06181761903020a063c65403020a061765403020a0800600021b0a061a5030a57060807603020a840608603020a83061a60003022306175000a0608070453903020a06086020a0608046360003020a061650019020a18085
  | 6, 0, 7 => 0x3020a06181a6032c020a061765403020a061a6032c020a0800603020a0608216030a060817076020a06081704603020a0608786030e1b0a06086020a0608047168603020a0608603021f060804631031b0a06086030a060800076020a0608000468503020a06086
  | 6, 0, 8 => 0xe020a0608046032c020a061a6030a06081a076020a06081a0460003021d080051903020a18086020a72060804603020a061e08631030a060807631020a060804631030a0635086030e020a180862c14020a0608603021b0a0617603021b0a0800603020a7206086
  | 6, 0, 9 => 0x14020a060850364020a0608603020a061707603020a080007603020a06177f6030e020a0845603020a0635176020a061e0804603020a06083b603021b0a061a619030a060807619020a060804603020a06083260353020a061a6030a060807046030e0a0608076
  | 6, 0, 10 => 0x64020a060804603020a06084a65a03020a060860003020a0621500030a061707500020a061704500030a080007500020a0800045030a460608076020a46060804603020a830608603020a06088168703020a06086032c020a062b6030a06082b076020a06082b046
  | 7, 0, 0 => 0x3020a0608046030e020a0608603020a06081a63103020a0608603020a060817603020a060800600030a060807500020a060804503020a060807603020a063508603021b0a06086032c020a0608603020a060845603020a06180865403020a060860003020a061a5
  | 7, 0, 1 => 0x3020a061750003020a0800503020a460608603020a06082b61903020a06086
  | 8, 0, 0 => 0x3020a06085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3307ff69960000001ce00003ffffff801f99f0000001c0259a7ff
  | 0, 1 => 0x30820c7f99f003f33fffffffc6300000018e18f82dfedff984139c
  | 0, 2 => 0xcf7d8c79efbfff1c31f07e67c007bb68c76996ffc0cc00019d9063
  | 0, 3 => 0xc70c7fe6104fff3cf3ffe7bec00fccf8006104003fffe005a65800
  | 0, 4 => 0xcf7dfc19e19f831c31fe18413ffcf7dfc78e78f833df6007e67c00
  | 0, 5 => 0x7ff6996003f33e007e67f9c30820006104fff1cf1ff800039c
  | 0, 6 => 0xc70c7c18e18ff2d32c005a6580084490000660ffffffe001841000
  | 0, 7 => 0xc73c7fff99f0000cc031984100003307ff9e9bf83ffffff8198000
  | 0, 8 => 0xc70c7ff6996e70c2080063a6be0cc4d8006104e70c208007fffc00
  | 0, 9 => 0xcf7d8000660fff3cf200679e7e0b4cb000966918c0001ce7fffc00
  | 0, 10 => 0xb7fb7fe00000033df6007ffff9cfccf801f99fe73303200000039c
  | 0, 11 => 0x84080018e78ffccec9ff800039ccf3cfc7ffff003103000639e000
  | 0, 12 => 0xc70c7c06104e700001ce7e67fff0000000000018cc209ce7e67c00
  | 0, 13 => 0x30827380000ffe10200063863fcffff8c78e18ffff33e0063863e3
  | 0, 14 => 0xffff80169960021124005a6580000007396996ffc000000639e3e3
  | 0, 15 => 0xcc4d8016996e73f33e005a65b9cfccf801f99f003f33e00259a400
  | 1, 0 => 0xffff801ffffe73ffffce5a65800b4cb001ffff0012012007e67f9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f056b4dd6297e441cc0007deffff0421f01f52be441c82c8a75a
  | 0, 1 => 0xf99dce7fddf7bfe000528377c67f910421ce18f82846d087cc939c
  | 0, 2 => 0x66d8c60cdf7bf9c3ff57cc8210a08698d4dc95281fffad7f31129
  | 0, 3 => 0xe70ffdff33fffffc73fd0336c42f800001f320843ffed5ad370000
  | 0, 4 => 0xe76c7c1fe19fab9c39f67cc93bde76dfc7cff8fc01980007ff8210
  | 0, 5 => 0x4a954dc02969bbe73fccffdef802211f32df7b9c71f80007dce
  | 0, 6 => 0xe7ec7cbfe38fe2802c005007d4aa6691420ffffffffffad7cc9318
  | 0, 7 => 0xe7fc7ebf01f7bc198010fcc92940110421ce1bf8bffc15a83f8210
  | 0, 8 => 0xe70cfd5fff6ef682084273b6be1e00da85ffe4ef69b8852fff82b5
  | 0, 9 => 0xe7604000cdf7bffc41087f8e3f0a6efbde000910b8409c67c8ff5a
  | 0, 10 => 0xa7fb56a0dc029419a410fff939cf99feb5f324e73e032a5000118c
  | 0, 11 => 0xa6e814bcffffffffc9de80c8294e70cfc5fffffff803ea573f8210
  | 0, 12 => 0xe70f7cbf33ff7b8641ca7c07def000fa94001b18fe6414a7c01108
  | 0, 13 => 0xf99b77a0000296982c52f3ce3f4fff0463ce18f97fb80007386fe3
  | 0, 14 => 0xfff2631fdd66b419a410fc0590859106314ddf7bc002c52f3b63e1
  | 0, 15 => 0xd885ffe4e73fbac52fccdb9cfeefa95f11f73be02c002c88210
  | 1, 0 => 0xfffb421fffff7bffeddefff8210fffb56bffe4a516012a57ffffff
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
  | 4 => 9
  | 5 => 303
  | 6 => 277
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4365f8eecbd526cd0593499b2ad78289dd7303d654d8e16499233301fd7d4420a4d6bcf
  | 5, 0 => 0x3821dcf73756adab35dd7d8835b56025357eccd0357e46c735788ad134421b7c32f815e7324fbdff3159427d2f7217c02f3bfa4f2de2902e2d75a4bc2c1882392ba2c98928c5a6f527bdfa522594ed48232cdc1a216aae51200d15111fae64591c6c4ff51c37a5991c168bed1a0980821920984418e9a88218a1574215fffa9415cdbd0015b64ad214ab472f12a75a5811defc6010f9650710c09fce0fd6416d0fbb749a0f2f613b0e6e7c9f0e1f18990d77e0280d64d7280af6b008092ea5f508bd863e0768a097067e0ae306686d54050d8bc204288ab203425ce702a298390283450a025fb02501a8de3600beac18008c8f5c0076dd01002ddea400007bfd
  | 5, 1 => 0x6b3550aa67efa77767783f64674622a866e771f066ba0f49665b5e916634ac31653667d864cc8086640fe06763549936618636ce612786165ffc3f905fbdf22b5faf4b785f46497d5e5df2175df2aa105cc2323a5c9852b35ab6485259dc2d9657395e09569193205632e26855d90bb555d2342e55796df953b285e752fa22df527527805268377a5078d1e4504427884fc0ffad4cf62a714bbde0974adafdfe49d6584149ca48454977a78948057f314798b6294712da574650d22d45df630345b5bcc74265108f403d6c763fef05863fb159173f539aab3e34dade3bea28ae3bb0bb333b8b77f63b6fda0e3b520a7b3b35c29d3b29ed4e3acd5ffa3aa9af3e
  | 5, 2 => 0xa7546a67a71efd5ba6e58fe0a692e9fca6597c81a5106563a4869feda427ef35a39c0815a189b207a186f346a11252359e1040f79d6ef7669be35032992a822b9731bf2295d77efe94f909f79385f51c92d215858ef27e3b8ec0617f8e61b0c78e387dd28e344e208dd59d688caa87f38b59eceb8ab5d65f896dc09988f189aa88eaa40587702d2c872e01f08705920586c6a85d8667f7a585da192185d830ee84c46055810934e37fda2b907dc5d77b7d1db9a07cbbffef7c5d4f377af1836b7ad7f202788d0285782e51cd7803523e76cd8ca0762a5d3f73750c1373388c6771ff6a8471b0435470ea94056fb0ef5f6f4395556eaa85556db29a366b76af48
  | 5, 3 => 0xd98488d1d9585539d56418a1d50897c9d4a9e711d48bb2a3d3847fe0d378c9f4d376930fd33bb9e4d2b01556d2931018d1eee3f6d000edf0cfa23d38cd791ba9cd37041acd1a6af1ccbb0b7bcc2ef81ccab40ddcca0e2c82c901321dc7b660ccc69f8310c68c9edcc6661595c58a7fcec4a64b39c2ff002ac2f3be63c2cce36ec26e32b6c240d00fc1e21f57c13a546ec092d7eac043cfefbd51bdd5bd38c873ba4c545cb9e4b2ddb65c10fdb5254638b51b53eeb50b2ceeb47f198fb378e8f4b1de1662b153f9fcae40e734ae2ab2b0adf895f4ade2367cad99e53cad6c8295ad210d4ead0dd1ddac2b0da8aa29a917aa0285e1a9a3d529a994d52da892afa2
  | 5, 4 => 0xffa1cb45ff50bfabfef744b9fd0db40cfcde5778fcbad2cafc5c2212fbb29d43fb4d05b9fb4aedf2fad2f0c3f99701bdf96922cdf7a45ecbf4f2111ef4bf56f8f4bd66c2f4bc1a41f49d882ff43ed777f3bdbb75f1886b59f16f69abf15e3fc4f1258005f0766f2def8b5b15ee58d64bec3b9130ec30d88beb82f204eb2972e0eacac228e9d4f881e8bab34ee61dbf77e3c1d732e335c3d3e2fa4938e24d6923e1eeb86bdf39cee6dc89f24adc40cfeddb60ec56db1606f1da2e9f5f
  | 6, 0 => 0x42e5c3df4287132742831b0e4149bbcb412fc6e540bda86c3fbc9c7e3ccc34383acbc1763a777c6b399ca66b393df5b3367fbd9435abe04d352ee47534e41ba734d6177a33054d3b32d20854327c7d04327939dc2f6d269a2f0e75e22d299f7e2b3219212b0b941929ea52e62962e93a28938e01285a2086243ffb442418867822b8f4bb2286e2db2100ebab2001ca001da82f8a1c751f171a404ce9145db8a31427e3451351829f124c7d471034f2250fd6416d0f161e380ef334200d14f4620cb67a640b8b0e640afefb050694ebeb05cb228a05304ddc04c36f2003b7da4a03b5e5e9023e0b8701fcf090018aaa500165ceae0112603d00c9958b00006513
  | 6, 1 => 0x7bdf91897bac8feb7b80e0d17b69c6d27addb37379847ba0794d838577fc9e6277e32820761bee3675488a7c744bcd4e7445d9ac73700db07295c3687234b29771be0765709cc632703c28f26ed843656c6881536965654269393e0e6921a5eb674d25b66711cf2a6685bbcb65b8335c659c1a78653667d8648c8d736446730f60ca41805f3e9b105d261f245ca9234c5c2c0a365a4c472b5a03f5eb53ef87fb5363749c5285d2f0523d81b051b16e51516491bd50825f8b4e47719d4e2f9c214dce4ba54d74c1dd4cb2e00e4c0c82974a6a4d9648cb8ba94779459b473ecbde4637ada745ab9a4844460e5c4441741444265af943e2c35c43bc545e433af873
  | 6, 2 => 0xb36c735ab2b79cd3b273cd67b0ecc6deb061d295b0587256af7648c1af2a4383aeea3562ae1a988cad8e852dac97ef53ac092051ab5134f3a9550c6ba93cae5aa6762fcaa4d17b18a44567b9a3b1d4eba323d1d6a0ffbe86a0a8e826a05639b79ff788ff9fba57d59ef9ae0c9de7d92b9dbc80f79cfe46fe9aea4c879ad404d69aa1fb479a15e7e898e273eb98cb39c29852f4fe9816f0069734d2d796abeb3496035f119480bef1938a29819132a1139130054090b5a53b8f6e5e9c8e58c91a8b14505d8afb7ec68af98e908af9579589728807869254df857113ac83cd2fa2837ea7848201200281a26f4a7f6599de7dffc10e7d1812c87c5e53997be157c1
  | 6, 3 => 0xed35f4afed28a316eca9e150ebdda1e5eaf3f0adeaadceb4e9c8cc3fe964381de8bab34ee85c0296e714b859e7146636e708ad03e6a9fc4be68852d7e6804f56e5b63f85e4f948cde4c76770e2325008e146ed82e02f146adff5a6efdb02d8fadae6b231dab5d8dfdaa42842da226944d94f56b4d7d2d833d6f5bc3ed614e71ed612a0ecd5fe33e3d5b63666d4547410d210ff83d1ac01dcd0da2292d0b6ed31d024fb53cef6ce76cef24d01ce755129cdf06ea1cd9b1e41cc187508cc003137c7d0788ec7902569c771c7d6c72d62cfc5ba9f02c57e2f84c45200cdc330bf9ac1b1fd1cc0e48d2fbcaa5343ba2280fcb80761e7b4e69fc1b4d3ee5bb447dafc
  | 6, 4 => 0xff343c92ff18b6cdfe6ffb15fe6b3c8cfdf10938fd3c3506fc32b63ffbdcfa7dfb7e49c5fad67edcfa1ee6a6f64c7153f2500e80f204cb47f0bdfbf4f0bb3d21efef21a6ee3f4a8eee343dd0ee1b43fded448ad2
  | 7, 0 => 0xfcde5778e8865fd0d56418a1d3b21256c7ac3e4dc2be4c71b479dde18cff9f0a6eaa85556888f6dc653667d830ead9672f8f293226460bbe1c168bed
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60014402123008042207100b00062010100c402d102880500031008440a20128980402c93208040007080b24022016480c402000084050240100b14c420120880402c83008058007100c00c52014881c402000000058260100b400220101014402020388040c05100840062014800c40200000002000310080000002
  | 1 => 0x288144028521080480051009000e2012881c402c40088040c07100b040a2016081c402d02048060262100a14c02012080c402000184048240100c048420162814402c50388059001100b200620120814402810288048207100a040e20142804402850188060064900a100a2014201c4020002840592601008280e201
  | 2 => 0x190202003004040040880800c110100080202003244058805100b100e20109082402913008059005100b200e20162980402850288050a07100b04022016080c402413008050260100a10c020162804402c50188050005100a000e20120804402810088050203100b240a2016481c40284008805a020900b10c0201
  | 3 => 0x20880800c51010018820200210404004288080080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4081040608080
  | 5, 0 => 0x1468c98145cb15284c612143c88a20081001e3868c16284880e10305
  | 5, 1 => 0x3895209460052222081024208d9d1c741164028f8d3c405023a70d8a
  | 5, 2 => 0x4c4f106070a8e5e55709440010f0081680580852b54a48284e08626
  | 5, 3 => 0x36e84070c15cb21429b1670dc50e1c71b0a2ad5a25407c69066c8109
  | 5, 4 => 0x5019253e34b3604fce8a7cf5e0a148100a140848a1c45d920028522
  | 5, 5 => 0x3b1e3338ada24304006424a3851114f90023a203863c15c92447208a
  | 5, 6 => 0xc15c9c9875f123ad8b00152e5001ed8f880e3430500e4115932010a
  | 5, 7 => 0x3a3c555a94cbb21474102374a89f223684f00586009c766a52220107
  | 5, 8 => 0x4011f1b5cb1c7c2870a3a2400256a4ba20419cbe3e3413eac74509
  | 5, 9 => 0xe454e182acd8402850a4a6db1e
  | 6, 0 => 0xb828522c58411504481222b82fb2bc4995e1402eb22b72dda2a09100
  | 6, 1 => 0x4456e9204cade4256d1151457080444af626488ab2657ad02142b1e2
  | 6, 2 => 0xbcc8ae105789126578932b59450ac02af82642af8224c89220456e8a
  | 6, 3 => 0x4408a926578565440b0001579161bd6b1120428122044995ebc28564
  | 6, 4 => 0x24caf00c98728ac78191515872de6403182b97ad00c888a820000ae1
  | 6, 5 => 0xbf931dc000890a6449912cb7305db649965242af222b7f1e400caf00
  | 6, 6 => 0xc800a82018c15db978ae1b77af124578a802456f5a140855ec594100
  | 6, 7 => 0x256d922040b28a44570124455963b570002bc28522be08a8a4597122
  | 6, 8 => 0x22018ad82c175115157c000002815d0008502
  | 7, 0 => 0x2850a142850a142850a142850a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 186 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 186 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 176 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
def pairsG : List (Nat × Nat) := [(0, 4), (0, 16), (1, 5), (1, 17), (1, 33), (2, 6), (3, 7), (3, 11), (22, 6), (23, 7), (8, 12), (8, 24), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 14), (30, 14), (18, 16), (48, 16), (19, 17), (19, 27), (22, 20), (52, 20), (23, 21), (53, 21), (23, 31), (26, 24), (56, 24), (26, 27), (30, 28), (60, 28), (30, 31), (32, 33), (32, 36), (35, 33), (34, 38), (35, 39), (35, 43), (52, 36), (53, 37), (54, 38), (55, 39), (40, 41), (40, 44), (42, 43), (42, 46), (60, 44), (62, 46), (48, 49), (51, 49), (53, 49), (51, 59), (53, 61), (55, 63), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 2, 3, 3, 22, 23, 8, 8, 9, 9, 9, 9, 10, 10, 30, 18, 48, 19, 19, 22, 52, 23, 53, 23, 26, 56, 26, 30, 60, 30, 32, 32, 35, 34, 35, 35, 52, 53, 54, 55, 40, 40, 42, 42, 60, 62, 48, 51, 53, 51, 53, 55, 56, 58, 60, 62]
def r2sG : List Nat := [4, 16, 5, 17, 33, 6, 7, 11, 6, 7, 12, 24, 11, 13, 25, 41, 11, 14, 14, 16, 16, 17, 27, 20, 20, 21, 21, 31, 24, 24, 27, 28, 28, 31, 33, 36, 33, 38, 39, 43, 36, 37, 38, 39, 41, 44, 43, 46, 44, 46, 49, 49, 49, 59, 61, 63, 57, 59, 61, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [60710285739012]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 11
  | 6 => 134
  | 7 => 340
  | 8 => 164
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9ebae8cf940cc9dee83ca36e067d8c0d8c5b1e6d4ab8b889f6eafe08aeb9f866a0153b26403262804674300
  | 6, 0 => 0x758f3ea774297a2b73bf5a6972ef6dca72e87a68710dbf2f70bde77a6adc05ab6a0153b2679425e866bf861a644ce0b96379ff8a61db8c155cd7238157b0af5250d3973b4dc83d8e4d97b7d34931c4c8488cea6d45187c36447eb34642fee4d33f95ae5c3f7a954a3ef87f153bcfa0093acc60b43a94dd9e39452d34393a4abb392f1922382b0c4736369b9135b422c032eafe2c2ee471112e3d23e22d77d34b2ca7cc942c1fb7682b4fd7bb2ae796e7249b79c923a8b0991eff7a931d4a39ee1bb9f6c01af635df19ba1388185ae16015ec3cf4152faee214c3aaeb14575dce143c44bc0f86f3620f568d100df0c8940dc2092b0cf0b81f09a7e2cd08d7f62e
  | 6, 1 => 0xf93ef8d1f8cfc7b4f5851674f4998b8ef3c12a05f1ecd2b4efb7e551ec4582dee9f15e54e5a8788de1ce3c1ddf44b6fcdea53823d9d65c84d854acfdd4678113d3f250b1d3f1ff27d3225edfd1af4a74d044f370d0191fa6cd917726ccba9725c9e681e5c90fa1e4c4acc54ebf666da2ba6a27ffba369944b4bb2c37b406666eb366e795b242d147ad165c6fac59af4cac3f7c6eab42051ea8b3ae99a79a5a4ba6fdbf81a5e717a5a067d7469efdaaf79e2417d59cdd57e499bd0b2a97a78488932b8eee8f8b31478f4176b68f37b8038edb6feb8abef05a89972396884c4af9871f3f94830519368003b4907f2cd48f7d523e387c686d067bbf6ef377efbb20
  | 6, 2 => 0xffa94659ff7b3ceffccb40e1fb577034fa210620f94acfae
  | 7, 0 => 0x3477943433f8b6f933e033d932c4c0d931f3ad76301c9a442f244e602ee471112e1d68462ddbe4da2d7eac952cfd4cb22c13df762b6d142c2abf74ef29ebfa572841347c26e2372a24bc32c92431381523e95a4621883b572016bee32014b8841ff483da1da213231c6ef0421a76b50e19d6702619b9c868196c97d4185ae160181b6ec81783d36c1682538b162026971586e4e015613a261370e8061357233a11b4999e0eeac9300d1a20270c4d96010c2d1daa0a51d1c709fb9995097f425508cb9ce10895d5190814753607983db605ab6a770514ad12049c90df04715e160408974203a7a7ad0361e5ad02c7e1c6021a30de015f401000bcc88900a8eff1
  | 7, 1 => 0x656ee7d064857a9463b72ebb63965c286376351f6245d47962266e7c6178d6cc60f2734e5f3c4a0f5e656a0e5d97f1e35bdb091e5bb9c0fe5ab8a9c85a22c19f5997d10e58c2ef5955eaa36554acc0f052bc8da351ccfdab50fcb6f250fc017750f4e59f5073a025503e3f224f6f88a34e42b01a4df9f4364bf1bf454b5a26174b237d8b4a04c69849693c0a4887d5014798997146f8474e4623f11045b5059c4517335244bf311f408610544070448f3fbcee743f96f1e83f36e8fe3ee60e733e4848ff3e066e433df6acf93d4fed473ceaa2313b0326b438615262376907f136c90eb036727dff35bd9f7035a12634355a85df35017f8434c3851934b3dda7
  | 7, 2 => 0x9340ec7092eed31490ad385e9007e3a18f69047f8f577a9f8ecc8e8d8e49b0f18d9ceb668be58ad68bc200e88bbf8e4a8b55b5f88b047cde89dd4802896e5210888b0dc68820d241874a584a870c485c869ca76286453eb984f31695838cae8a833c7e9483079e278232e664819b4b08819ab9cc7fda735e7e9e811e7d6e9ad67bac4d1a7a451b03789e7b0c76bbf7e376af784d768b955475885984755c3d4f74fb6bb774730a6571cee00e71afb55271541dde7150dfa170f394566ffd81ad6fc2e2136eec8df16dce963a6d72199c6c873f416afb3f026ad5427669b46fdc699d81266930df5d688e3dd56773c1ad6739e71166c18c796641774265dc2b35
  | 7, 3 => 0xc16eae9ec0a7fd53bf52f044beab9042bbebc4febbe6e79bba760891ba606b29b9dd9279b8fe78c3b60754e6b558942eb4aca29eb369edcbb3686ebfb35f22cfb345a3a5b2a00218b1b80fbab1a60c98b1200722b0ff93c3b075b182b05b9922afbef88aaee9412baedbeef0ae45eeb5ae448bcfaddc392fad7136f2ac2a5629ac203c81ab49c28aab42051eaaf7e2b6aa25f412a8255610a7070867a59a240ca34690bea307e057a18ed7a9a13bd84ba0eca533a09a8ddd9f7bf9f09f67cab99efdaaf79e2dbe589daa7bcd9c926e6c9c8f302f9bea9eb89bda45ea9b6f9ad19b268e799a43ff8697b2375996816d6596305e109553881e94502a6593a2254a
  | 7, 4 => 0xf1ce1097f0f73096f0ba83bfefa703a7ef7db586ef57b8faee091011ed2d3eceec19f343e9f1eafae94bd022e8cf8ba4e7deeac6e7bd6f55e77177a8e6e489dbe6334511e626c786e574e9d2e4c24696e4966ad9e398d376e38d9811e2dcb27ae2cbffe1e2b7708de112bdb2e0addcd6dfa83d6ddf138139df0bc77bddff65f2dca985b1db94eee6da7ab10fda1a3f7ed95e4051d854acfdd823951fd7899138d75e8d0fd73f0427d5cae496d5a576d8d57f7a4cd3cbe778d2f50777d2d4b27bd24558f5d1e29601d1256833cfd785f5ce84e14cce846d20cdebb28ecbb2878ecabe2c2bc928a34fc8e85d97c66f5291c664df07c53b428bc4a909ccc1fd94be
  | 7, 5 => 0xffff0634ff86098aff486099ff0a3806fb88fb78fb3e6e67fb31eed1fb26bad0f8ec2452f8cfc7b4f82e5cddf7c43d1bf6f0d81cf5471d38f524d273f426ae25f41c0488f3a1c7bcf37209e4f36d449c
  | 8, 0 => 0x5a910ab5595bb8d458bcfd2355fdc57d4f85907a4b550f714a258bc54a026ac848be36e94514c0b444aae8624307780a41e4c453417604ab409f8ab4409e34a43f643da43f521ef63d7b1e3a3cf2ea2c3ce83b323c79d3023c5cd0913aefec363a2919be387f886f36fa74a835a8333934d1c21a34bd92e330452eee2ee5f83b2c9d909e2aa9504826c74c062595651922f2b3901ec41a3a1d0c61251c1a73291b9b06e31ae55435189246be186b8f5c180f157b16ed244d16c885cc15303b88140ddc32131d3b5412b537450f1faec60d2c2e290c11c00d0ae68dfb0a5133e10a4a180909c8d28f093db68008cb2a3506d33f7402c7e1c601dd076b01737d88
  | 8, 1 => 0xacd99b96a8fc3611a8aceb64a6ea9da8a4c92733a3bebdf8a0c6aa12a08ce91fa07a6a93a039bc459deb9d439ddb52d89d717a869cee05e09c31e4e49b0132a198fd6fd795feb81b95cb9afe94ea215094dbd1b492e1305c91ffdd0790dec3a2909436918ed4acb68d8425078c27a7848a7a9a9d881c49d687abe57286ac8c4885cf5b4385a3bc0f84fccbd184135e9584013fe78128f3f380b185227ed5e67c7c3a52057b7c8fb07ac3e1087ac297f576b73a47742c1b0373a4843a700149d46cd46e566cb455396bf5ec266afb3f026ad542766a75398c6986998d690b8184679b211f644d152061b0ce8d603fd0126013f4556001d5a75c5597f65b8a9b54
  | 8, 2 => 0xfffdfc59ff0a3806fb1f7172f9db42bef8ec2452f75ba0adf3c7c4c5f029aa86ee18b783eb406b8fea36d74ae6527f1ce27df1c3e2182b15e1c02f6edcf66048d7a6873cd6494dafd6363344d4034cd6d3f12e28d118e234c6579413c5825014c2d474bfc169a7a0bd880469bc41653bbab4727aba11faf3b9a45e1db8db3bf4b1f1f8aeb1838f47b0316723ad7136f2
  | 9, 0 => 0xee12c54de5f2c308d43a869fc43bc065c02871debc1d1430b03b1c5f8f8b65ae4e31041e46d957713e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000fffff0f0f0f0f0f0f0f05555555555555555ffff0000ffff0000ff00ff00ff00ff00ccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0f
  | 0, 1 => 0xff00ff55ff00ff5500000000ffffffff0000ffff0000ffffccccddddccccddddffffffff00005555ffffaaaa00000000ffffffff00000000aaaa5555aaaa5555
  | 0, 2 => 0xfff5f0f0fff5f0f0ff05ff05ff05ff05f5f5f0f0f5f5f0f0ff55ff55ff55ff55cccccdcdcccccdcdffff000000000000000000000000ffffaaaaaaaaaaaaaaaa
  | 0, 3 => 0x55555555ffffffff0000ffff0000ffff0000000000aa00ff00aa00ffaaaa0000aaaa0000000055550000555500000000ffffaaaaff55ff00ff55ff00
  | 0, 4 => 0xff00ff00ff00ff555555000055550000f0f0f0f0fffff0f0ffff5555ffff5555aaaaffffaaaaffffffffaaaaffffaaaaff55ff55ff00ff00aaaaaaaa00000000
  | 0, 5 => 0xf5f5f5f5f5f5f5f55555505055555050a0a0f0f0a0a0f0f0fffff0f0fffff0f0f5f50000f5f50000ffff0000ffffaaaa00000000ffff0000fffffafa00000000
  | 0, 6 => 0xffffffff555555555555555500000000ddddddddcccccccc00005555ffffffffff00ff00ff05ff050f0f0f0f00000f0f0a0a0f0f0a0a0f0fff00ff05ff00ff05
  | 0, 7 => 0xffffffffaaaaaaaaf0f0f0f00000f0f0ff00ff00ff55ff55ff55aa00ff55aa000000aaaa0000aaaaff55ff50ff55ff50aaaaaaaaffffaaaa00000000aaaaaaaa
  | 0, 8 => 0xffffffffffff0000ff55ff55ff50ff50ccccccccccccddddffffffff000005055555aaaa5555aaaaff55ff55ff55ff0000000000fffffafaffffffffccccdddd
  | 0, 9 => 0xfafa0000fafafafafafafafafafafffffffffffff0f0ffffffff55550000fffffffff0f0f0f0ffffaaaaaaaaaaaa22222222333333335555ffff5555ffff
  | 0, 10 => 0xfafafafa00000000ffff000055550000f5f5f5f5f0f0f0f0ffffffff05050505f0f0fffff0f0fffffffffffffafaf0f0ffffaaaafafaaaaa00000f0f00000f0f
  | 0, 11 => 0xfffffffffafa0000ffff5555ffff0000ffff0505ffff05055555555550505050ffffffffffffaaaaaaaaaaaaaaaa0000fffffffffafafafaffff0000f0f00000
  | 0, 12 => 0xaaaaaaaaaaaaffff0000000000005555f0f0fafaf0f0fafaaaaaaaaaa0a0a0a0fffffafafffffafa05050505050505050000000005050505fafa0000fafa0000
  | 0, 13 => 0xf0f0f0ffafafafafafa0000fafafafaf0f0f0f0f0f0f0f0f0f0ffffaaaaaaaa0000aaaaf0f0f0f0fafafafafafaf0f0fafaf0f0ffffaaaaffff0000
  | 0, 14 => 0xfffffffffffffafaffffaaaaffffa0a0f0f0ffff000000000000aaaa00000000ffffffffaaaa00000000ffff0000f0f000000000fafafafa00000000fffff0f0
  | 0, 15 => 0xf0f0fffff0f0f0f0f0f0f5f5f0f0f5f5ff550000ff550000aaaaffffaaaaaaaafffffafafafafafafafafafafafaf0f055555555555500000000000000000f0f
  | 1, 0 => 0xffffffff0000aaaa000055550000ffffaaaaffff00000000fffffafafffff0f000000505000005050000ffff0000aaaafffff0f0f0f0f0f0a0a0aaaaa0a0aaaa
  | 1, 1 => 0xffff0000aaaa0000aaaaa0a0aaaaa0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7030210005090f0602085030602080e5030602010d50903060c085090302080050b0306020850a030602085090306020850703060205504030201005
  | 6, 0, 0 => 0x1e030602051d609040602101c60a040f0602106090306021b1a60403021000196140602100d0e609041815020560904171402056090f0602050d604160602100e6090414150205604140205000e60b0403060c10609040306131060b040302100061203021000116
  | 6, 0, 1 => 0x4140210000e6092403150226628030602100d60904032502056090427060210609040315020560b040f060210609241806022662203021b000e6032502100d0e6092403060223609210602100d6092203060208609042102050060903060c100d604030220001f6
  | 6, 0, 2 => 0x4030210320e60b0306021b1a609040302053160904300602106090403022d05609030602100860904032f022e60904030c100060904171402106090f0602100d60302102d0d0e60a030210000d6092c032b0205609041415021060a0306021b1a62a03060210296
  | 6, 0, 3 => 0x9031502050d6030205000d0e60b0403060205612030602051160b220306021b609043a0602056040306023938609180602050d6000903060208509040f060c10637030602360d609030635050d609040f0210006030602100d3460403060c100e60904330602106
  | 6, 0, 4 => 0x904033e0205609030635100d600070306021050903022d050d609041802050063704030236006033e02100d0e609040335050060903060c1b1a60903021b001a60403060205196220306021b196040f0602100e6093d0602100d609043c0602056030602233b0e6
  | 6, 0, 5 => 0x4031502050e60924030226006090403060c0560403060210416092203060c1b6040306021019604180602050e6090f06021b1a609043c06021060a030602050d609043d02100060b04030602106400403060c1060306021b1a0e600040306020153f030220000d6
  | 6, 0, 6 => 0x90403064510604180602100e6070306021011609160602100d6090403060208609140205000d609040f060205609220f06021b60a04030205006220a03021b00609030602081b644040306021060b030602050d604032502050e609220306024360904420602056
  | 6, 0, 7 => 0xa0403060c10609040f0602106040703060210609030602481a60903060c050d6030602100d19609040602051c64712030205006140602050d0e60b030602100d64707030602106090442060210604031502100e609033e02050d6090403060c1060904460602056
  | 6, 0, 8 => 0x9210602050d609030602081a6090403060549609140210000d60009030602435030602200d1f6
  | 7, 0, 0 => 0x4d47120306021070403021005000e73f03060210200d704030210000e29704030210000d0e70009033e02100d6092204140602107041203060210117090403060210197090403021b050074c09040306021074709030602100d70904030602391074b09030602050d73f030602100d0e7094a04030210007
  | 7, 0, 1 => 0x9040302100011700471203021000603530602100d0e75209040306021072804034e06021074704030602050e70951040306021072204030210000e74b041203060205709040306020550709030602100d4f73f04034e06022074d09030602100d70403060210260e709040315021005700030602050d0e6
  | 7, 0, 2 => 0x22040306021b0e70904560306020573f04030210000e70009041806020560904030602231a70904035506020570904035306020570037040306023660a04030602101a700090403063505654090403060210709030602050d1a7220a040306020570009220306024862c04030602050e700090306021b1a6
  | 7, 0, 3 => 0xb04030602101a7095d040306021070904030602055c71e03060210200d704030602100e1175b09040306025a75904035706021070009040315020560904580306020570903570602100d70004030205000e6003f030602200d63f04030210200071e030602100d0e709030602050d1d7090a030602100d7
  | 7, 0, 4 => 0x904030602230570903060210640d7630a04030602107092c04032f020573f2c040306022070904140602052670904160602106270a04030602100d70904030602106170904036006020570009043d06021065f0904030602107095e040306020571e09040306020570912030602050d703060223100d0e7
  | 7, 0, 5 => 0x904031502052674d04030602100e7092a0403060210709030602100d1f7000924030602266001e030602101d6282c0403060210709030602100d1a70904036506021070904144e06020570914060210050d70904180602052675b09040306020570922030602050d74b04030602050e75b09220306021b7
  | 7, 0, 6 => 0xb22040306021070904120302050070904030205000d70904034e06025a709030602100d387090403060210667003f040302200063f09030602050d75909030602100d709030602105a0d709030602050d3b70009041806021060403250602100e74709036006021070904030602052e71e0403060210117
  | 7, 0, 7 => 0x9140602050d60904140210050070963030602100d70922040302050070922034e06021b709030602050d0e70403060210293870403690602100e7000904032502106000a0403060205600220a0306021b60903060210620d70968030602100d7090403060267107034e0602100d0e7000904031502106
  | 7, 0, 8 => 0x4030602050d0e70904036c0602107090403060c101a74709030210000d70904030210001f75b09040306021070922030602100d70904030210001a70903060220050d709030602106b0d7092c04032f0210747221203060210704036a0602100e70903530602050d7090414060210267220403060210197
  | 7, 0, 9 => 0x1e09030602050d709030602100d727030602100d0e11709040302100038709040306021071704030602100e7070904030602056f7092c041406020573f090403020500709040302105a0070904036e060210704030602050e2970903060205360d74709041406020570904036d06020570904144e0602107
  | 7, 0, 10 => 0x4030602100e1970924030602050d747030602100d0e7593f040306022070403060239100e70904030205000e70903060223050d704030602101a0e709220302101b0073709030602050d70904030602051170047120306020567309030602100d709680403021000709040306021b1a72204030602050e7
  | 7, 0, 11 => 0x3f04030602200d709220403060c1070009140602100d64709220306021b7030602101b0d0e70903750602100d75904030602100e709040f0602101a70904030220050075b0a040306021070903650602100d7220a030602100d72c030602100d0e700090416060210609030602100d747000904140205006
  | 7, 0, 12 => 0xb040306021060012030602101167709040306021070903060210360d74709041406021070924030602101a70976040306021070403060210620e74b09041406020574d090403060205709040315060205709040306021b62709032f0602050d709040302053600704032502100e29704034e06021b0e7
  | 7, 0, 13 => 0x924040302050074704030210000e700040306021019609034e0602050d728220403060210700092203021b0063709040302050077309040302100070004140602050e66328040306021076304030602100e70903060205260d73f2204030602207092c041406021070904030210003b700030210000d0e6
  | 7, 0, 14 => 0x904032b06020570004030602201f60904036906020575b09030602100d74b030602100d0e70904164e06021070a04034e06021070904037a0602107220a040302100070963036006021070904030602057973709030602100d75b4712030602107092404030602267090403060210117090403060210787
  | 7, 0, 15 => 0x9032f0602100d709030210000d1d70904032f02106270403060210500e70904032f06022670903060248050d700090302102d0d6090306027c100d74b09220306021b7000904210602056092203600602107097b040306021070009041402100060922040f0602107040302101b000e70924030602100d7
  | 7, 1, 0 => 0x37090403021000709037f0602100d7000a030602100d60403530602100e70004140602100e60903060223103b72a04030602100e70904140602050d70903021005000d70904037e06021070904147d06020570904030602104f74b0904140602107090403020526007220a040306021b700220306021b0e6
  | 7, 1, 1 => 0x94a030602100d7092c030602050d70903060210800d709040306021079709220414060205700090403060c1064c09040306020574709030602050d7092404030210007030602100d0e3872204030602103475b09040302100070922030210000d70904030602051a709220306021b1a74712034e0602107
  | 7, 1, 2 => 0x403600602100e709030210000d3b70004032502100e61e04030602100e703060210050d0e7030602100d0e29709840403060210709036d0602100d70904030602108370904036a06021072c0a0403060210709030602100d827090306021b050d70403060205260e7590904030602057098104030602057
  | 7, 1, 3 => 0x963040306020570963220306021b74712030602101170009030205000d65b04030602100e722030602100d0e70403060223100e70904030602052971e04030602102070968040306020570922040306025a704034e0602050e74704120306020575b3f0403060220709030602100d6f73f09030210000d7
  | 7, 1, 4 => 0x47090403020500704030210000e38704030602100e7178709030602100d70922040306020570009040f060210609030210000d0e70b09040306021070904140602100d7090403060210867000a040302100060904147d060210709030602100d1170903060285100d709030602101b1a70009030602233b6
  | 7, 1, 5 => 0x30602100d3b0e70903021020000d70904180602100570904030602101a7
  | 8, 0, 0 => 0x4034e0602100e70047041203060210747092c04030602108000904034e06021b70904034e570602108000904030602103870009030602101b0d7003f090403060205700590904030602107000904030602105a7000981040306021070922040306021020800092c030602100d7004709030602100d7000904030602101f7092204030602100e8
  | 8, 0, 1 => 0x4b09030602100d700090403060205367004709040302100075b0922040306021080009040306022005700000904140602056000963040306021074d092c04030602108000904030602050e7000009030210000d6000922030602101b7000904030602102974d47090403060210800090403060210627470904030602101b800096804030602107
  | 8, 0, 2 => 0x904034e060210058090412034e0602108000009220306021b6004b04120306021070904034e0602106280904034e0602100d8003709040306020570073090403060210700090403060210507474b09040306021085b3f090403060210809040306021005268000904030602103b70000030602100d0e6590904034e06021080009040302101b007
  | 8, 0, 3 => 0x9040306020526700090458030602107000004030210000e60009030602100d1d7000904032f060205700090403530602107092204034e0602108000009041406021060004030602101b0e700220a04030602107002c04030602100e7096304034e06021084d4b090403060210800092404030602057004704030602100e74b0904030602101b8
  | 8, 0, 4 => 0x904034e0602100e80009240403060210747090403060210058005b0904030602107000922030602100d7004b04030602100e700090403060223107470904030602100d800370904030602107000904034e060205700090403600602107001e0904030602107000903060210050d7000912030602100d7470904030602105a83f0904034e0602108
  | 8, 0, 5 => 0x9040306021026700090489030602107000009030602050d60009040302100500700090412030210007000904030210000d700090403060210887092204030602101b8003f09030602100d70009030602100d3b7000904032f0602107092c2204030602108470922040306021080904034e06021020809632c04030602108092c0403060210058
  | 8, 0, 6 => 0x9040306021b05700094a040306021074b09040306021005800092c04030602057000903060210200d74b0904030602100d8000903530602100d7004709040306020570004030602100e387000922040302100070009030602100d0e73f092c0403060210800000a04030602106473f09040306021080904034e600602108594b0904030602108
  | 8, 0, 7 => 0x471203060210600000904030205006002204030602100e7001e09030602100d7092c0403060210208000922040306021b7000904030602106f74b09220403060210800090403060210487003f0904030210007000403060210050e709220a04030602108092c04030602100e80004030602100e297000904036d06021070004030602100d0e7
  | 8, 0, 8 => 0x9220412030602108092204030602100d8090403060210050d8004d0904030602107000004030602050e6003f04030602102075b4709040306021080904030602100d1d8004b0904030602057003f04030602100e7092204030602101a8000904030210200074b3f0904030602108000904030210000e7000903060223100d700090403060210117
  | 8, 0, 9 => 0x92204030602057000904030602106470904030602100d0e83f09220403060210800090412030602057000904030602050d70904034e0602101b800003f040306022063f0904030602100d8470904034e06021080904030602100d3b80009040369060210709632204030602108593f09040306021080009034e0602100d709220403060210058
  | 8, 0, 10 => 0x47090403060210118000904030602101a7090403060210200d800090414060210057
  | 9, 0, 0 => 0x4030602100e64b09040306021070009040302100060904030602101b7092c040306021074709040306021070009030602100d60904034e06021070904030602102070904030602100e70009040306020563f09040306021070922040306021070904030602100570904120306021070904030602100d7
  | 10, 0, 0 => 0x904030602106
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
  | 0, 0 => 0xfff0f012513fcffcd30f038f840300f07f52ff19f0d23fff0f03fffc0300f03f003f007fc00aaaccf2daef03e00f80ad2d48f0d2332cf0fc707bfcff
  | 0, 1 => 0xf03f02ff007fc230000002daefffff000f0fc0003fcffaaafcfedaef0fe3ffffffd25130c23fff0fd125100000ffffffd251000000f8fa2c0e630e23
  | 0, 2 => 0xfd70f03ff9c0300f07f02ff01ffc23fd70f03ff9c0300f07f52ff19ffd23aaafcfedaef0fe3fff0f012510000000000000003fcff0f80ad00e60f2dc
  | 0, 3 => 0x2d08f0d23ffffffd2513fcff000f0fc000000000f80afc0e6002ff0f80a000e600200000f02c00030c230000002daecf3dcf07f503f19ffd00
  | 0, 4 => 0xf03f003f007fc23f070503f19c0100cd30f03dfec0300fffff2fffff0f230f8fafc0e63fefffff0fd3fffcf3dcf07f52ff117fc000f80ad004000000
  | 0, 5 => 0xfd7ff2fff9f0f23f070503f19c01000d00a000e000200fff0f03fffc0300fd70f03ff9c0300fff0f03fffcf3dc0000002daec0300fff0fd125100000
  | 0, 6 => 0xffffffff59f0d23f07f52d21100000faffdfffbff03e0000f02edaeffffff03f003f00ffc2332cf0fc2013fcff028f0fc0063fcfff03f02ff007fc23
  | 0, 7 => 0xffffffd2f70f2dccd30f0105000000f03f003f08ffd23f070503f19cf10000000d00000f0dcf07f503f19ffd000f80ad2deecf3dc00000000a60f2dc
  | 0, 8 => 0xffffffffffc0300f07f52ff197fd00aaaccf2daef0fe3ffffffd25130c23f0705d3f19cf1dcf07f52ff19ffd000000002daecf3dcfffffffffff0fe3
  | 0, 9 => 0xd00000f0dccfb0fd38fe4f3dcffffffffffc0300ffffffff59c0100fffffffaf940300fff0fd12f70f2dc05002000400fc1ff07f5fff19ffdff
  | 0, 10 => 0xcfb0fd105000000fff0f03f59c0100fd7ff2faf940300ffffffd751b0c23cd3ffff8f87fffffffffffaff40300fff0fd3aff4f3dc000f0fc0003fcff
  | 0, 11 => 0xfffffffaff40300fffff2ffffc0300fffff2fffff0f23f07f52fa1940100ffffffffffcf3dc0f80ad00e600200fffffffaff4f3dcfff0f03af940300
  | 0, 12 => 0xf80ad00e63feff000000000030c23cd30fd38f84f3dc0f80ad00e000200fff0fd3fffcf3dc304f02c701b0c230000000500b0c23cfb0f038fe40300
  | 0, 13 => 0x506bfcffcfb0fd38fe40300cfb0fd38f840300cd30f038f87ffff0f80ad00400f0dccd30f038fe4f3dccfb0f038fe40300fff0fd3fffc0300
  | 0, 14 => 0xffffffffffcf3dcfff0fd3fffc0300cd3fffd0500000000000d000000000ffffffd2f700200000f0fc0000000000000028ae4f3dc0000002daec0300
  | 0, 15 => 0xcd3ffff8f840300cd3ff2f8f870f23f070503f19c01000f8fafc0e60f2dcfff0fd3aff4f3dccfb0fd38fe40300f07f52ff19c010000000000003fcff
  | 1, 0 => 0xffffffd2510f0dc000f02c0003fcff0f8fafc04000000fff0fd3fffc0300000f02c00030c23000f0fc0000f0dcfff0f03af9403000d00ad00e00f2dc
  | 1, 1 => 0xfff0f012f7002000f80a000e600200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0000000737e5cc3af6b8f862765003a529b19e0d23ffc0003fff8480afe3f083f847fc80aa2cce2484713e0ffc5ad5b19e8d3333c50947079d89a
  | 0, 1 => 0xfe3f5abf847fda10000003ffff7fef003fffc0007b7f5aa3edea484717e1ffffffc00068531ffc5ad400008010ffffffc00008010fffa52a4e664529
  | 0, 2 => 0xfe3af6bffde6f67fe3f083f85ffc82cc3af6bbf9e2f67fe3f5abf9dffda3aa2cce2484713e0ffc0000000000000000000000737e5ffc5ad64e61f2dc
  | 0, 3 => 0x1b19e0d23ffffffc0007b7f5003fffc0000801001c0f7c0620037dffc00024e604008003a528000605210000003fff97acefe3f083f9dffc82
  | 0, 4 => 0xfe3f083f847fda10000001b1980802cc3af6bfffe6f6ffffa52bfffe4d2bffffffe4e67f7fdffc5ad7fff9fadefe3f5abf847fc80ffc5ad400008010
  | 0, 5 => 0xcc3af6bbf9e2f67003a529b19e0d23cc3af6a0e062765fffaf6bfffe6f6fcc00003bf980802ffc0003fff97ace0000003fff8480affffffc00008010
  | 0, 6 => 0xffffffdb19e8d33003a52800000000aa3edea484713e0003a52bffff7feffe3f083f85ffc8233c50940001909033c50944061d098fe3f083f847fc80
  | 0, 7 => 0xffffffe4e61f2dccc3af6800062765fe3f083f9dffda3fe05083f9d9f8820005ad40001b2d4fe3f5abf9dffda3ffc5ad7fff9fade00000024e6172cc
  | 0, 8 => 0xffffffffff8c81afe3f5abf9c7fda1aa2cce2484717e1ffffffc000080100005ad5b199bad6fe3f5abf9dffc820000003ffff7fefffffffe484797f1
  | 0, 9 => 0x3fffc0007b7f5fffffffcfe7f7fdffffffffffeef7fffffffdb1988812fffffff8f86a775ffc5ad64e61f2dc55c1215b7b8ec1f003fffdb19fbff7
  | 0, 10 => 0xffffffc00008010ffc0001b1980802cc3af6b8f862765ffffffc30188812cc3ffff8f87b7f5fffffffcfe6e77dffc5ad7cfe1f2dc000509400019090
  | 0, 11 => 0xfffffffcfe0c018fffa52bfff8480affc0003fff8480a003a52981860521ffffffffff9fadeffc5ad64e60c018fffffffcfe7f7fdffc00038f800000
  | 0, 12 => 0xffc5ad64e67f7fd000000000060521cc3ffff8f87b7f5ffc5ad60e00a254fffffffffffffff000000030180802000000030180802ffc0003cfe04008
  | 0, 13 => 0x7079588afffffffcfe0c018fffffff8f86a775cc3af6b8f8737e5ffc5ad40001b2d4cc3af6bcfe777edfffaf6bcfe6676dffc5ad7fff8c81a
  | 0, 14 => 0xfffffffffffffffffc5ad7fff8ea5ecc3fffc000080100005ad400008010ffffffe4e60c018003fffc0006a7750000003cfe777ed0000003fffe6f6f
  | 0, 15 => 0xcc3ffff8f86a775cc3af6b8f862765fe00003f9d84802ffffffe4e61f2dcfffffffcfe7f7fdfffffffcfe6e77d003a529b1980802000000000011080
  | 1, 0 => 0xffffffc0001b2d4003a528000737e5ffffffc00008010ffffffffffeef7f000000000000000003fffc0001b2d4fffaf6b8f862765cc05ad60e01b2d4
  | 1, 1 => 0xffc00024e604008ffc0a424e60624c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 138 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 138 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 138 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 138 then wireAt i else 0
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
  | 5 => 23
  | 6 => 473
  | 7 => 2016
  | 8 => 693
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa210620f6874ecaed717895ed4c2f79e776916bdcfafcf7d43585aec8315591b7bad9f394cba48486a701387ea37ca47d6be1e764cb3df647da8c614415d34032dec133264306421bc771ce1b0b51f412a40aa206f786ca04abf216
  | 6, 0 => 0x280ab57025af1b42257b3c3224a45c31243138152418f074238e73ec224886be21a1424720d921aa20d3d9321fec0c171fab47c71f7d58821f232a691edeee741ec41a3a1e88742c1ded3a391c3e678d1b9e927d1b30be7f1ae554351a755d051a2c019b19fa089419e0fc1619b9c868196b8b4918a60a7018667dc9182bc5e6174b436a1603466915e6266714b20cf414086f8712a43f090fb71aff0fb606520f343e280ed212710e6b1e3e0e2146200ce01dd50c9137920c43be350a7f4ee209b580bd097206fd08c6299908a714d30847a798082f8ed207f74a52072c37f006b7ff04065557ef05ecc2ee05e5318a03ddfe97026628df0059885900198634
  | 6, 1 => 0x46894df5461f508645487085448787f9447ce3554459c9ea43a4ebb143a4ce5742ec560042de58b442cff474426bc99f41be2506417a81cf4126cadd40cc51043fb9c1a73fae660e3f25fd303f082ffe3e345c823df477883d80ef473d7b1e3a3d6089e83c0909523aa4143c3975bb453950c99d39202e413879e99c386a73d937cf882037c8003637110ded3684aedc34bd92e334ab5128338e8add3385f8263374727d336b2dd7332e701332feed4e32d313a232d17cb1326a887e3209c3cc32021a8631238218310b21ea3024775d2fa4693e2f5fb9a12f556a122e8ce0e52c4711d82bedc5d12b83a60f2b7031d72b57d6c22ab3b97029c88c42295ca390
  | 6, 2 => 0x7089f173702b45056fd531076f32cc9e6e9901f66dce3ec56b3f9cd46aecb69c6a394182699d5ae369904ec967af4434677ea6c867734ea9668cd2c666427f57661467a1660ab14265f58bd5656ee7d0653d59ad64daa815641d25ff6344aef1632b195e620d670761abb19660f2734e5fc62c505f3c4a0f5f114b5f5e177c725dab634b5d3318d95a22c19f59c60ea158bcfd23584d05f35738c89656bf59b455ed8bd65520a6f5547043fa541d378553a917275354d4525346578452ce3353519d467b4f6f88a34f5741024f02fe524e838fd64dd705864d0be7164c42c72c4c2bdac54abba9104a026ac84953456348facd0148e063b146fc03a946c1b2c8
  | 6, 3 => 0x95521fb29551dd6894b1cd8f94425858937a661892a96043920a1995919aa82a90ad385e8e54373c8e33b0768e17e3008d6c805e8d59bf7c8d5005f68d4bb7958d1472f08baeae748b7e11088b2d4e918abd3d158a7a9a9d8a51a20b8a4f9bed896e521086ee1b2485daf65585b60a19855684ac85330a39850ad51384fccbd18464003e84437937837725b18310b59f829ee2e58239d59e823172d881aacd8b7ff33fb47f5b88137ecd52bf7e5dc07f7dcaccc77c9df7527c2cfebf7c1aa37b7b3832d67ab6d2f379c3405279122a8578d60861786fae3a768ae33f75b3d54b7484140c73cb3afb72d6a9c271fae4ea71eabe5671e07b3570c44dfb7096fac4
  | 6, 4 => 0xb04c36d4af2cb8d1aee8b753aeabf98fad4eff52acf5d050acd99b96ac9ab39cac1ef04fab39e7c1aa280e3ba9b57459a8fc3611a88c3ee1a7dc47e0a7b55ee0a79d40e4a6e3ee4aa63fc380a5dd8462a59a6641a5564fb6a5363430a528492da4e0dc78a4da2d0ca4647bb4a409ce84a34690bea22489a7a20ef601a1ca3707a0cd8f35a045d3e79fbf4b769eb63d339ea165819e7b9a469e3c3eec9e302ffc9e2dbe589e2cd6169e1e8b899dee01cd9d9609859d7ba7379d290ee49d04a42f9ce8f44d9c82001a9c12144c9bd1d8019bb1aa669ba5bd279ac1330c9a05fda899d75284989fbe3b97c16bca97645a5697378989961a563996053d6d95ab1932
  | 6, 5 => 0xd41e9489d38c7980d37e4266d34f3afed18e0737d1256833d0683dd4cf54d149cf395201cf0874e7ce84e14ccd4d468fccb3f376cc5120b7cc1b0ff5c9a04d89c98f0f75c95fb967c80d889cc7c050a8c7b29091c60655a9c48b5772c44d7d6dc3769d6cc2e65355c2d474bfc2a4d4e0c21df5c9c19cda02c11f479ec066feaabf22752dbef5053abedbd679be69df7cbba463c7bb6a6c29bb63c496bae3eb25ba4015f4ba19c079ba170c41ba04a7adb9968a82b98347cab91a75eeb8e91c62b852c37eb84cb187b8086eaab711908ab5dd9a34b4f67469b4aca29eb46466ccb3286e11b3057fc4b2692c8bb23d27bbb1fc85d2b1a27f24b16bea9eb0f4be35
  | 6, 6 => 0xf524d273f4f9d3c3f4e7b969f4cd6003f4bea8a3f4b4db43f4a3b4a2f42c5ba6f3ce47f6f3ccd4a1f3c7c120f34bd92af307df27f270a1cff26f60eef1ccc050f10016ffeff26df1ef8bcdfbef1b8df0ed786e66ed2150faecdb2a90ecb73138ec49b8b8ec0cf2dcebe74499ebc24527eba71730eaeb6526ea1a2707ea05bfe9e9929a14e8ca1ef9e7772d12e6a8bcb7e6527f1ce603a49ee5f53474e574e9d2e458c67ce43cc951e4236343e3c99959e32ccdb0e28725d6e24337d5e2146329e1b045d5e0b0cb3eded29a59de66be9fde167681ddd18323dd82b20adcb9649cdc07d8eadaae7260da085788d8be031fd8a9ba4dd727d851d5ace93ed4d1b38d
  | 6, 7 => 0xffc21017ff64cd6cff240698fe142f22fdbc5e20fdaefc54fda830cefd97cc98fd2dacd6fc5dc037fc48bce7fc1db866fbeca1d7fb9d11b2f8fb8b5ff84db17ff7f24404f78be3c0f7560a7bf5dedc51f5aeb4b4f59588a4f55b60c6f54714fcf5453e0d
  | 7, 0 => 0x8c04d1d088ec9d50883b66b086df8bb083591010812e9d208028ac807cb813407c6446507a1618d07850d32075ef39d0750f592074a9e190749dc20073f35800735b008073325e0072c37f006dd0edc06dced4306dc1cba06d1977a06d133fa06a947f10694c2350683e8ed0674bcee065b88aa0620bd3c05ecc2ee05a5dd6605810d2f057fe0da0533fba6051a9f8704fa6d9d04d064d1043d33b9043137f10405c08203f28e3f03e863b503e0152903ddb4b703d42f3f03c61cd003afd08103ad58cf0371beab036514f10364cf8f02e65fec02e42d5302a7bb830265ec6202463e470245bf830221091901eebfd701b60d1500c50723001528ba0010041b
  | 7, 1 => 0xfb391260fb19ba80fb172a50fa403fd0f8f22d10f5e8c8c0f52f7e70f27162b0f232de10f1faec60edabba70e86711a0e79731a0e68f5ce0e6169020e5684bd0dde4b6f0dc576640daeef0b0d4b6ee40d37803a0d16ec7b0cd494d50ccafe550cbb9b490cb2e1170c9328990c7d955a0c11c00d0bf1fbec0ba8a9e60ba138d10b9e8c080b7a8be00b70e1e80b66943c0b5d6d290b53b2d70b24a2690b1b6c470b099d750ac4becd0ab1ebd10a9cd3050a6f545e0a668a080a4a18090a2632930a200d4a0a0f27a80a01adfb09f9653009d41c9d09c8d28f09baeccb09acb38409980d660993718c097a53e009691cef095537f9093db6800931d263092f65e9
  | 7, 2 => 0x1841fcd217f4ab0f17dc6b6817bee38a178f9dc81769b9701737fa65170b3dd3170706f5170095b516f3997516e4f06916a13f0116a0d74d167ebc1d16272e141601a06e15c56983159b4cde159301331585bdc9156e7f6c155737d015303b881515e26114c1c479149a4ea114916fcd146907d9144ddb3d1410a82113fda563138bc72e133bd65512f5bc5712dd98a112d6417512b621211255565b123727b512354ac21231c29f1229b727121f887d11c9fc591194d57e1182c6e9117ddf40113fcc38112b6c90110fc78210f945ef10f31c5810c79138109959ad108dfb0010873aff106e2b611056c74b101cf3100fdf613e0fdb63180fcdb3e10fb89c5c
  | 7, 3 => 0x1fce16b31fc1b3651fa76a351f99a97f1f904b671f64e52f1f4abe3f1f2940421f24e3771ec8cee61ec41a3a1ebdfcf91eabde4b1e85d81f1e82e74f1e6e6ef41d7fe65b1d7a68e61d64beba1d1a31a91d173a331d0c61251cceec901cbc6c011c8277381c54452b1c0377111bd392571b9b06e31b67bfdb1b5c23861b5aa7ce1b30be7f1b23c71b1b0cee2b1adb9ef91ac426e21a939d131a812e9f1a3f93451a28899f1a2265071a181d6d1a0a201f1a09085a1a0397ba19ed676819d6e25419ba77fe19814002196926bf1968ee0f195e4838195708111924cda4191c880718f4e10a18f4153718e4745918da7e6718b26e22187627b3186b8f5c18667dc9
  | 7, 4 => 0x2726dd47270999bf26db802f26bb68d426b85e48269d0485264b5eef262615ab2613f6fd25fd7cc625c5d1932597e26925836aef2561caf5255eaa50254920962525ce5d25029ba324fd744124fce11724e3b3282465f4e2242a74e023efb98523b251f323aa133923a12dde234fd88e2343ced9233bab0922b0f35f22afc1f5228611c72284b333226708832254b62c223fc74c223ec96b221bd38f21f5914321e820aa21d8db4c21c06e8b21701c6821677a512161cccc214d3e85213b82992104769e20fb4f1320edd6ff20e5768320d3d93220cb0c8a20b45b6820b14afe2079f9a720654c812051b98a204e5a73204cfb9c1fe205301fd17d591fcef5c6
  | 7, 5 => 0x2ff7ac792fedd83d2fd90f922f94bfb42f8e91a42f8670182f775b232f4cd03b2f2664432eee210f2ea3657f2ea3201d2ea07b222e1f778a2e1add622dfd8d012dd5e4112dba570b2da2fbfc2d9502332d4ca52a2d0065ab2ce31b062cbfb75d2cbb319d2caa7b6b2ca651be2ca5acfa2ca054372c9c3fd02bf7c72b2b8962062b411ce62b3e9fc02b351a482b32ee6b2b3290202afbe5a92ada82fe2ad101ba2aca669f2aafe6892aa950482a71985b2a62b2842a5af2ea2a20277c29c95011297f4b1a297400f8293c0fd528e07b2128b7dffc28997e9b2885da4d285eafc8284583ac282ec36b282e0aca27e2008e27872db92773e486274b73702737a5c4
  | 7, 6 => 0x3709d18b36dc834836936f6836817d763659bcd53648c2b73620a030361a875c35e7bfcb35b6dd3635ac22d835a4da96358f846f358231293576bc21354c0f9d353ffe89353f36783532e67c352654443502d30834d3ac5d34d1c21a34aeaf24348ee9a334663523345c48993457b942340e40b1340c055d33df7b7b33b8069c33a80e3b339a4d6d338c9ad23385f82633725b2e337098c0333fecef3326806b331102a8330c451532dfb21b32b0148932ac8e81328aacd032887c6f322a4df6321b134a316e3c87311656bb3107d3ae30ec4ec230e763cc30da716d30c2219f30b123c530a9567f308a8d7e307c57413044b910302c87ea302a0ae3300d7308
  | 7, 7 => 0x40677ecd40587af63fc6f07c3faa646c3f67eff73f0b3c833e695c5c3e51fe3b3e4480d63e313e683e294fff3e098a5f3de6cc3b3dd895033d739b503d6b71c53d5db2783d4d12c53d1bf2473cb7623b3c9e943e3c7bdb083c771e663c5cd0913c0771773bfbc27a3bf4154f3bd23dc43b7148763b27d3a13b2662273b2508f73b02a7df3aefec363ae45aa93ada7dae3ac40a993a9deb413a728eb63a6372fa3a57ddc13a5731083a5372933a46f6ad3a4153e539f7320a39f5ae2a397c9292395f96ae3946c717391f6c3e38f9f1d038e99df938df448338c12eb9388ed1743872f20838367f473805db1037f131a53734a7b8372a87ed371fff31371be021
  | 7, 8 => 0x4852601f48240f18481bd556480d3d1e47c0936847a969a647a0981e4794c8ff47869c2c473a6d9246d9577146cfadf846c1b2c846a5aa934697f60b469151e1466217a9465ec409465486874646e00c45f4fb8345dd1c1545a4de7d459ded534591ff1b457ce1024566e4914561370c452d3667451526ee4514c0b4450fbe9044e9c20444b0b53e448280fb445383ff43f9671443f8662a43c11da543bdd24743a6d47543a4a4f9437f917b43734da5436960f9434d002343327a6c431abbf643174d5442fd434042f9159c42a5c7fd424c735b423f8f0e4231ea0341be98b9419fa15541953c0c417604ab40fdf0b840e06b1a40b04b7940afbfe7409dfa87
  | 7, 9 => 0x52084b2c520551e451d54e515104401150d632f750b9f53e50b98cc05081680750429db55013ea855011dd494fe884164f968dac4f85907a4f5a6fd74f1c75a54f0a1a614f09552f4ef8dc934ee201a54eccc47a4ec30f3e4ebdb7684e83672f4e7332bc4e5bc7d14e31041e4e2ff7f04defa2b84deb64974d7c1ea04d5415874d2671384d121f5c4cefaf374cd3f7294cc3be474ca53e9f4c87034d4c2e2dab4bef9b8c4bb6a0f34b9779ef4b5abdb94b550f714afcfe734aee95694adc05874aacdde34aac3dc34a9c663a4a058ddf4a026ac849b03c2b498aeb9049706d6e496ae10d4909972048acad0948a98b8848a0c9da4860daab485e935b48558ac1
  | 7, 10 => 0x599470e7595bb8d4594f0c9f59166efa58d6963f58acce9758a0143c5874c9ef58612ef1580cf400580aba2258039e4a57db40a857856266578258d05773bdf3571c26315718f8f75710d06857106ce856f73cc156ed834756d73f1f56c321db56ba74a256abf8c15679d0435675d74f56713ef956590b955615530655fdc57d55e7a0d655d9162255ca7c5c558ba28c55784b9c55733494555f10de554860d65539a68b550f9dbf55073dee54cd2663548cc5b55478803b542a9fec53ed427d53dc75bd5396465d5385da58535d66b7534c3a7b532862f0530f7a3a52996d67528cf084528577355271f78f5270ec6c526918bb524b30b652368d01522087b8
  | 7, 11 => 0x60e5b79460d6c19560c8f9b3606da59b605c2bfe603fd012603482b5602cee78602bde886013f455600d094a5ff7d54a5fef18d95fdd15045fcd3a315f9f75fc5f66e6445f6459b65f4c913f5f30f9f45f1e84675f165cf25f0fe0325ee0352e5ed1d7c75eb355125e88f3ec5e0ae56f5e0044cb5df298bb5dee6b6b5d4631575d3a39e55d13824f5cd935075cb2738c5c8e9f345c79e38a5c46243c5c4617e25bef74535be7e2d45b96d7675b35fd075b26af105b212d615aedf30a5aedd26d5acce2325aca5d735a910ab55a69bac65a656b815a64b4d15a5f46385a55be6c5a1effc55a06035559e37c0159cb464e59c808ea59b8f8d459b0e45a599d706c
  | 7, 12 => 0x693d9ecf691e016969168fda68ff83c268e92c4468ddca6368c3f13e68a3fc9b689eda76689777d8687a19e86821e50d67f8d46e67f8c41b67c3a34567bd3c87679b211f67767087676e5419676db85f6768cb3966c0728d668c08886684cbfb667cc29c6678e44966621f5f66606e586653a3d9664bccff6625159d662141df65d9faca65af630c6575a416655c4e5a6555e603655258d665310470650c78006503415364a6aa8e648f1a2b6430b85d63e43a67639d7a816397fc726374cfd5634e7c64633cbe4b6311e73162e9c1c962bc2e5c62b4f35b62adb27b6272f8466241b5f76205d88361eea8e661c7627361bfce0461b0ce8d60f8d64660f7e3a5
  | 7, 13 => 0x71fe46de71ece1b871ebea7c717d774a7168899b71686d2e715da114714d3d337124adf07114f9d670e8ab9670e551cc70e3ee0370e0d1a870ac39d17084376f706b86f5704a659070025fa86fef05cc6fc2e55f6f7b6ca96f508a4a6f1b4ff26edf7c9c6e6dbd796e07b1dc6de2735a6dd70a656dc5812b6dbdca856d96b3616d4fb0a56d2479296cfba4ef6cb455396c7da07b6c3062ac6c24c4ee6c2278c76c0ecbaf6bee9c076bdc4b156bcc8d236bb38dc86bae951d6bad69396b9ca6a46b7aa4ea6ad963c86ac5e7666ac0678d6aa9d6126a5e2e496a41c1ec6a161b426a0ced6c699fe53c6991695b69904ec96986998d697c5b6069548d24693e0e7b
  | 7, 14 => 0x7ac3e1087a9eb29b7a747a087a5ac6337a5716df7a372d2179fd2fbd79f2dab479d5350479c9e69c796f8bd67915561478db4aa878d8d13c789de8b6786dfc597862d689785ddb12784a37a4780e15a177c708b577c666a777a0feac7799289e776a2b53773025fb77300fd3771e700576c2489d76a6eed2769b913b767a2845766a83c47661ce19761777c475f001ec7590c5d1753c1a05751d262c74f44fdf74f0902f74cc570674a9319b7480d2477472151274653a047440dbf174391d8f73ff5c9c73e7ee5673cb3afb73c185bf739c80e87394462073722950736c3eab73609e9973603d67734d347672d87a3472a64171729b2e07723dde11722f6230
  | 7, 15 => 0x83cbd3c083b377ea83b31a7d839f310e839db7c28392ebcb8387f4038369a809834c23248315c73282c9e5be82c16af282b0af5c828b485b8277192482641cb9825513cd823fe56f823c15fd81975c2381957b358162bb0681573a698153a394814c09da8147aab0814109e78128f3f380d3e75480c6784c80b18522806943d1805199b480458e7c7ffd68267fca39d47f5b88137f4a638f7f348d087f2ae24b7f295a5c7f1dbf9e7eeda02d7ede64a67eb814087e9f37be7e5eb0787e5db9427e384acd7e151cff7de629e77dd33d867dc7732a7c9f7e7c7c85f1297c3700197c2e85b57c1ebfe47bde17317bd8a2127b8055d47b7c8fb07b3c63047b103aa8
  | 7, 16 => 0x8c3afb688be403908bd6858c8b90331e8b6a2f168b34a47b8b2d69678b277e8b8addff2e8addc68a8acd927d8aac706d8aa2abe88a7a9a9d8a4f9bed8a1656d289dcda8889c7447a89c21aea8952d7948928487388c3bb4f88c355e788a972778898b694888486d1887b09918869664f885da7518838fbc388320b9e87f2185f87e29fff87d4a50f87b698fb87693cd5875780d2874f8de98746a1cb873c288b865fd91e865f7def8641203785eb09f385cf5b4385c3ded685b2a22d85b1d8b385a7cc8385a3bc0f85940efa8574e55285721f6a85646c2b85437c808521cc8f84f74de584a52c1984135e9583f73f8a83f6625883e2274583e19bc583dbb22d
  | 7, 17 => 0x949410e39485e12294818a609475b1e394726a869466b5f39437159c941f7fc49418d2ec9413414f93d56e6b93cfe37993a98caf9396c2b6935cf7b593593a8c934ff48a93384e8a9307cc0b9301c3f992ed94c292ce46f592646ea3923619c092063f1191ffdd0791f26bdb91f0135a91b813ea91b41eab9180cfe590ccfe8890a4b56090943691906c0573904507849044a3f6900e35ef8ff96af68ff3586c8fb464b68f8b65ae8f6f7fe28f4ddcde8f2f8aec8ef1cae28ed3aa658ed298248e64b5868e6302838e5910f58e4b49138e3d634f8e3270a98e26e5f78dc02d048db72a9c8d8425078d15fa1a8d0a84aa8ce1abea8ccad26d8cbb13f68c7cbb37
  | 7, 18 => 0x9ab9bd379a91b62d9a759f419a56ee569a3cf16c9a1dcd2a9a05fda89a030f4099c997e499ba47d099b4d66a99b2b20c99a4bb02995d02aa9957211d99542108995097ba9937be1a993636ee991fee15990ffb6b990e95b298f5fe4c98b61d5698a206619897bb2598591b9d9836ef26980f33cf97e859e297d1cea797bbf10997b291b3979e95799781008d9773f442976c89139747c8749726b58d971329b996d72ef996d013219677bd2a964ecda7964c72dd963193be962b571295feb81b95dd264195d6492b95cc8b0495c7433b95c3b198957a442795779210956ddcd49556175c954d6df6954c91e4954a07bc94e8795694e19c7794bfb2a9949a1183
  | 7, 19 => 0xa26fa34ca26ac316a241a4fda214873fa1e53f60a1c22db6a1b636a0a17dddd8a1607947a14a8c27a12496a4a0b62e74a0b0d0eba093d74aa0855b69a07a6a93a05bb1f0a0573ceca006866a9fbed9729fa3366c9f8844ec9f56ae149ecf8c939ecf60d39e6f30de9e503ff39e454e899e33d4ec9dfb72369deb9d439dcf7e389dadd9749d72802a9d4e037f9d3f16bb9d3e8f329d3df8079d1ecbc39d14bd429cee05e09ce503cd9cb402869ca1e3d89ca0aa3d9c8ac0209c87a5cf9c82001a9c6d66999c31e4e49c0945a09c029e899be2b91f9bdd22859bab20199ba5a9de9b9703f59b6995939b2dce579b22ec0b9b0132a19af3a5179aeb76b19abae159
  | 7, 20 => 0xab65e7feaaf36980aadb85f3aab955c8aaaa4cdda9ca4d2aa9c34916a9c2e99ca9925c3da9851227a9851150a9744f92a8866956a85b9c23a84a90f6a84315e6a82101fba79d2202a7752a14a76cd643a76b4f4da75d1072a743d37ca7352dc1a73369e3a721479da7153f15a6ee38c8a6ea9da8a6bc5e71a6b0199ca697cd48a6768364a5f1ecc4a5c927e6a5999a12a5912c5fa555cad0a54b1580a54714f0a51841d6a4fbd245a4f4b66da4f18a74a4d4300ea4d35194a4b7b929a4addc64a47370f3a451de7ea445b28da3ecffaaa3e854e4a3b74bbea3a09916a39c9fa5a38e7a68a375a935a3731f65a344c293a333f748a32d150fa2daea41a28a69a4
  | 7, 21 => 0xb42dc75cb4122ae2b3cae623b35e0849b34d471eb33ce522b320141eb3162dc0b3129c5ab2ed23ebb299699db23ccd8fb2069b61b197c2b1b1838f47b176d427b165918ab0f45aa7b0e3b6cab0e12fb9b0dcbed4b08e6291b0772feeb03b1c5fb0316723b00c731fafdad9ecafd5efccafa392a4af957413af949ca3af81c9c5af7e5c2daf78aea8af6a54ceaf552038af470c66af2bc6ccaedd819caedd696eaeacd1bbaeab72f1ae8912e2ae61e737ae619d0aae4f062dae40f7faadf95653add89541adcd7a96adbb5be8ad818e10ad3be70cad21d1fcacfdeca1acf6fa26acebc603aca10b94ac8550d0ac40fbe5ac0816faabf9e0bdabd61055abb8bae8
  | 7, 22 => 0xbc4e049dbc3b9256bc1d1430bbf2c6b6bbecc5edbbb9ddd8bbb4f983bb806acdbb6bf353bb151e4fba6ddb7aba6c5355ba4714d6ba2fc850b9f8020cb9ca7d3ab9a8cac8b985498cb9720104b96eb89eb954389eb93a9098b9244151b9238bb6b91f1d91b8da6036b8c10c94b8bf1ce9b8b4c543b8997bc3b88ec8b7b87a7005b86683b3b82ebfcdb802dc33b7d3b0e4b7b6ff89b7a8f6efb7901f62b78bbab3b7401fceb72f4b60b72bfc32b6ecff02b6e903efb6e2d1dcb6837379b66db2f5b645a547b6358400b60a28a2b5ff4747b5e1844eb58ff299b554a760b541d441b5216170b51960c5b4b27f72b47bed3ab46b6fb3b46a87eeb4660b32b448d8a7
  | 7, 23 => 0xc368bb42c3453c22c319e2a8c2f087e7c27d16ffc26e9b1ec26af851c22b236ac2034a76c1fdb18ec1b1df49c19cda02c18ac36bc171ea6ac157bd32c14d8895c1438dfbc12326f1c11499b9c10adb92c10593c9c0e46e0dc0e1b026c0df4715c0c5fa01c0c3705dc09fd083c091d8acc08bbe84c062bd7dc02871dec0074296c001148dbfe0d06cbfc6f6c6bfb0bb14bf92ac5dbf8fc338bf851e63bf7262babf653cc4bf1f539ebf1361a9bf12365abe9f0fa5be9b4843be6fd1f1be69df7cbe6189abbe43f634be31d786be04ba19bdfcbc5bbd9d51f4bd63b217bd5f69aebd5c6ceabd55ac4fbd2dda18bcfe4169bcf80b4bbcd65278bc8cd216bc885194
  | 7, 24 => 0xcacf2217caac0d7dca867fc3ca809efaca6a6ab8ca546425ca537f57ca243338ca011952c9f3d846c9c45eccc9c03996c990969fc978e544c93615f1c92b40e1c9054455c900de10c8f98b0cc8e2cba9c8da031cc8ac3fffc8a53b6bc8897092c87d6749c87c4895c87a937dc86aea85c85f9c7bc82744dbc7c050a8c7b69b6cc775e74ec75da8f3c75c52b8c758fffbc7482f02c72a8082c722c4afc6d90c65c6ca0f67c6af14d6c686c8f2c64c00a3c62abf24c6205165c5f87b2fc5d82793c5cb22fec58dfe2bc5825014c553eeacc53eb494c532c1fdc50d9204c4f4feadc4f17c22c4e571b1c492aefdc4828b8bc45b15b3c43bc065c405f0aac3c143e6
  | 7, 25 => 0xd39eec29d388e184d35e178cd35d4250d342b7c3d3370e3dd300a3e0d2d200f6d2b65212d281ea23d242f8e3d21a4e1cd1e84d7ad1d4b423d1cce4d6d1bac628d19abbccd1967357d18042d5d17bdfe5d17926fdd17225bbd130e37ad110c9c8d10ff778d0f8af51d0cfa936d0b349a4cfed907acf7c607ecf73c5f6cf12b045cef74cf6cee27a34ce8ad382ce87419dce6b659dce6b0b63ce43ae61ce0a5812cdfbffc3cdefb0f9cdd100f8cd4016e2cd3e6520cd2585cccd18a10accffafb3ccc52a17cc7a28d9cc5b0663cc4e89a5cc32a41fcc2a050dcc1d501fcb957383cb7d8f0bcb4bff35cb349801cb16b70bcafc3a61caea07e8cae7dc61cae45718
  | 7, 26 => 0xdc20a30fdc15be7adc0b8b92dbff3966db6dff49db3dab48db31ed0cdb27b5cbdb24685edae3d806dad3c4a1da8d216dda803c01da7c2b47da6a53e4da61dd2cda50817dda4f6143d9fa4268d9e0ee8ed9c76370d9ac918fd99fed98d96bf2c9d95bb36bd94804e8d91eb794d8f3e2e7d8c624d8d8c3bfbfd8ac13ecd8910bcbd8687675d83420ded825bc9ed7db0a89d7806269d7781e3dd734ab98d7076ef5d6e7a459d6e2b88bd6a4d1c7d69eb6ddd631ba0ed61a4d78d5e6dcbdd5b41e40d59a8a9ad57fac65d558a97bd555b7f7d5443201d51f7162d4f3c4e7d4f171c4d4d3b822d475a5e5d43a869fd430d163d40806fed3ca8f6fd3c51035d3a8e0f7
  | 7, 27 => 0xe50cd6afe4ad092ce4a63fcce48f5f95e4844c2be46f7636e458c67ce414a759e3ff5d22e3d3bdeee3b83e5ce38f2d78e37f5dabe3764d97e3518b52e3412cc1e32ccdb0e2d452cfe2d1c9bae2a3a791e29557f5e283c095e27552aee2436074e23141c6e221226ae1f74cd8e1f35799e1938d46e12ddecce0d36f7fe04d6edddfb96348df99d6a4df96d62fdf739b43df6e7151df6ad04adf58f5d2df382235df0936b1dee561b0dee4c313dee18701dea374afde9849e3de8a8201de83f433de53bb01de50ece8de4dbcd2de49630fde3b6f58ddde2f58ddadcb11dd6aec7fdd4c907edd076004dd06e3d7dcf66048dc990143dc8e32f7dc79da45dc46d9cc
  | 7, 28 => 0xec87d0bfec6e369fec64835cec489e51ec41d777ec1d97a3ec0546f3ebe840e4ebdbf8d8ebb426e6ebaed3bfeba52384eb8f5511eb7e1f2aeb5e58f4eb5bbcf8eb5983d4eb584f55eb406b8feb222eefeac36ef1eac34fe0eaa78c21ea8706daea698b8eea5edef2ea51b237ea302edeea18a4d3ea181b8be9eb6b25e9d791d3e97f9331e97494e8e93d90ece93b0ce9e935373ae8e13f4fe8bab8e2e8aa9c7ce89dba3ce881f5cbe843adcfe7baf5ffe7751ba4e76c92fde7566ab9e75621b1e7311744e7253829e71705cde6ed781be6d9f1c0e6d3c175e6b6f618e6ac0150e62b425de5ffadd5e5fd94e7e5f2c308e5e1b3ece56e18dee542f83be5260c39
  | 7, 29 => 0xf4065738f3ee0630f3e6b4a2f37da64df3733036f36b879ff3320c08f31a232ff30bd393f2a6c64cf280ddebf25261f5f23c1858f2091ed0f1de31ecf1bb55b5f1784439f153a027f136cbbdf1167821f100029ef0d31038f0c49457f0a863e1f0a4ef4bf0933babf0799319f05897d3f04f03a7f04df3e5f047ce9cf02fdee6f0296f4defed47b1ef8bcdfbef2c4c96ef0ec581ef015542eec43870eec027a5ee91d2c2ee848777ee838cb0ee803053ee461ac9ee36c9a5ee33f0d4ee2e8df6ee201e3dee12c54dee04b134edf34286edf00c4ced7dc820ed7b3b92ed6973f8ed53f630ed41d782ed26731fed04ae95ecf958ccecd30ed8ecc5cb2aec99ef6d
  | 7, 30 => 0xfb2abd33fb1e07bffb155584fb10d8c8faea6e76facfb439fabe92b9fab0dfb1faac740bfa9321d7fa61e6c3fa582a20fa5100d3fa4e962dfa25ad8bfa237a67f9db42bef9c92410f9c5a654f9c5922bf9c44b15f9bf23b3f9b38880f97a29b6f93a5051f9313480f91c22e6f848f742f821a1bdf7c6d136f7c46fa3f782419cf7813a1af7717167f768559bf75ba0adf75b3d8ef744f45ef73f81a2f736787df720e0b3f6fb34a4f6f4ac3ff6f4507cf6b5bc52f68e4a3df66671a5f60d72a5f60c94a5f5e05daef5b4f1e4f53ba919f517993ef50e11a5f4d2a7daf4d0f0ecf4c930adf4b303e2f4a423e9f4a1f9dcf48e01d5f42eb9faf42694a1f4211c37
  | 7, 31 => 0xffc4e429ff945926ff7f6c7fff46578cff3d1588fef7b384fef6abf1fedd3cb7feaa6c72fea4321afe7e7e7afe69be24fe24198cfdeaed64fddcba63fdaefc54fd90ee05fd676c26fd3ce5b2fcaa14ddfc8bca0cfc7614e9fc5b6cf1fc20dd5afc1b9f22fc0d22e2fc021a49fbc42e5bfba17666fb9c1d90fb62f4eefb50f6a5
  | 8, 0 => 0x179ba568178028051773f91517416487167ebc1d167506e1159b56a614f312d4147be17a147387c8141f8fdd13b478a2133606d912d88d1712a43f09128177ed126f593f122bc8a911f546a611c9fc5911b6e00f10eee49c10dfc44d10af5719109989db108a8de8106602d20f970d4b0f52f7e70ecd7e060eb2ba8a0e9187990e6b1e3e0de1f81f0db3a33c0d4c5b2b0d359d660d31a8270d2e3d660cda57470cd4669f0cc838990c5bdf350c041eab0bedd9ed0b8bbf6b0af1fed60a9f6c0309efeca509d69a710907828d07f0d02407a3890607852a5a07540f0806940e5505c078cc05a02dba0544cdf60402104d03e572760132a60a00f26ece009cec3f
  | 8, 1 => 0x2b7a0cc62b5379482b384c952ad2a9b42a9cb8fe2a5066c52a3604122a339e292990644b292c0d972900b4f728a5bcb427a4a97827928aca268e2ccc2563fe1925029ba324f1d90e24ba3ed62492319723937e85226bc2442238b79e2232fccd21f40ce021d460ea21b4474221a9023c2136416c2085ba6f204508b51f505e561f28e87e1eb180c41e5873bd1dbf2e791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541c91f0b51c8d2d2f1c3bd1d81c1160c61c02e4e51b96e8611b54b30e1b36540e1ad3e37a1a51558f1a4d160f1a3039c419c2d80519b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae18b98c20
  | 8, 2 => 0x455fb1d04541e848452bb7f6443331984422c4e7440fed9243fdcee443ee7c4343cb072843a4ce57438a0115436b49e5434d744142ed440f42a809fe41a234a6414c6349412582f0400015073ff1a89f3fd89f2f3fd242ec3fc0243e3f1911403eca17bc3eb72f933d9f9c853d9cd9ed3d41059b3d0bb5b13d084ce73ce7d84a3cc117773c8ae61d3c05e1c63bcc4b8e3b9517d93a9cdd1a3a4a87f93a1aa6c23889bf7237a1d1e4376a4f6936aa157735db239333dbc03533ac494933833edf3354954533513a6032db8bcc32c96d1e326a887e3265f79931c32ec331b30d7c315f0dca30bf5dbd3069bd2d2ff1212a2ea7d59d2dbb214e2cf45da32c8995d1
  | 8, 3 => 0x5e4f53365e471a635c6c86d75bf8a09c5b7badac5b1760205ad310425ab5abb15a9a33625a44828159428c4e57c4634856c7b294567057c4563a363755e7a0d6555e780a552f3dc75514da2a5400b90d53fc1e2653e9ff7853d9433553ad13b65325690852d41b9452b2351452652dd551a2f1b5516466395123e0195111b38450d632f750c1bb7d50ba5f8b50a840dd509cfade4fed6a864fc5f4ae4f1c75a54f01e97c4ed13bb34e14e5134def43ed4dcff4e94d476b1d4cfebf194cae6cf64c8d80f44c42c72c4be20cd84bba97004b8b4c2a4b0d46544ae5bac34a93910d49c137dd4937a4af48a30f48479295b94749554c46d9577145d1eda145c57163
  | 8, 4 => 0x749a204b7414985b740279ad73f742fa73be14ec739f2b3973793d247278be20724ff73c71e3fb2171cfa26f71801e44712a2db970821968706ffaba705b213270519bba70227bd66fef2b266f36b6b86ee525036ea16f056e3ca8b56d97aec66d42739e6d16df326ce0bd3b6bf2d3266bee9c076be3cd786aeac5db6a866f276a498d116a314b076a20792e6a0e5a8069904ec968f8c50e67a3692b67360e8c6722ad006716b47367108e526640f86d65962e4f64ede01564bb1a686438425e63ff7f4763e020e463ce0236630363cc619f6a4561318505611f665760f5b64260c081b760965ffb608a602b604bbc7e60364b425fecffb25ee65ec95ebd6c47
  | 8, 5 => 0x8b3625d889941c6688c8f86088c3fb8588a3b6dc872633628646d6de861a5c81859d96c685823cea857f377784d2c1758402ce3783b31a7d83490ab08319913682fc9636825a76bf824f20f6824ebd768201726981a2fbbd816c4ed8814773118124f5e781127705810644fc80d29a39809d616c8077f719804dee4d80067e947f2d59fd7e2a903d7dd7bdf57dc3c7c37db0481d7d57e2b57c42909f7b9abeb87b4367897af98ef17ab727867a98c0657a5bb7ea7a5ac6337a076bf279fc07f67937382478e4f5a278d7caf178ba6f2e7799289e778709f076e1ad9c76cf8eee7663a7c676518918764d3db575b7bbb075a33707759045d874e1c74f74aebdfc
  | 8, 6 => 0xa451de4ea3dc3944a3d3d878a3ac4ce7a304b735a184c90da0bdc985a05927dd9f9b20929f36c9de9ee8568d9df24a1a9de491ff9dd97e959dc6e8679cf9c3bc9ca6bdbc9c82001a9c4dfd449c26fc249bea8a5f9bca85189b87d20b9b4c7f429b237b579a8d182a9a7af97c999e3acc99661cd898a7fe439839f57d97b3be8397a2ad889790a9e0977c745d97181da9964fc4fc95f9626495b97c50959b5dd2958aec45956af0e495546bd09492ddb2948431fc9406f9df93bf864e93a06ffc93080b4c928a0576923c7675917f8e979150519690c13cd3903af60b8f95124e8f0950aa8ea1b5b78e3118c78d29a2818ca877188c8c40a78c0b847c8b9a7c8c
  | 8, 7 => 0xbd541193bb553d6fba322c81b981579cb96ac126b9653685b940c30cb93140c9b9046fc8b806c79fb800f691b7f96484b7acf0edb7794bf6b6b375dab5f481dbb5e0fc76b5611d4db535655eb51da5ecb413c523b401a675b3ef6d88b3c7f7b0b399a266b19e29acb1295a81b0bd8805b0b06ff8afe37ca7af8e44b8af7aafbbaf359018af0a244eae6ff2a8ae5dd3faae08364cac6105fdaba98afbaba7945fab858806ab2b8525aa6baa8ba99d0106a9536d8da92e1f67a91c00b9a906a98fa8fdcabba8f48ae1a8dc75baa77550a7a6bea662a64e8b36a643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da54e664ba549f6c7a5312b42a52b97c7a5095950
  | 8, 8 => 0xd58f793dd5053b33d35f5289d358ca24d304bc80d2b37aa2d277431ed271ba71d23eabb7d149dd79d03a22d3cff609b7cf54f589cedaf033ce63f497ce16f6e3cdef810bcde6a237cddc3d11cdc8ba32cd52d7cdcb5da1a9cad7f953ca965058ca94fea2ca93785dca5896e9ca1e5d15c9ad816cc972257ac92fe007c9123a57c90dcec6c87c4895c7fd48dcc7abb727c77d5d96c76b3ee8c6dc9e7ac66c1ee5c6457565c629c73fc5742e9cc5547d17c52d073fc492f2f4c3753fb4c33bcbb0c3101f35c2157f87c18ac36bc1522335c11b76cfc0edcc81c09467eac08ae272c088584ac026c9e4bfeb7902bfb0bb14bf75efa6bed51344be769f18bdb79b24
  | 8, 9 => 0xecdb2a90eccf062fec85e6b5ec663512ec61777fec01c0ebebe13684eb7d2b56eb6b0ca8eb5bd121eacf38b1eace13c6eac36ef1eaa4dc92ea5d0618e9f6ba3be95ac8b5e9430aa7e8dba282e8a202a5e892c0b4e78c552be7311744e72b167be6f82e66e6c3db03e6a45857e6918e0be62388c3e5685c65e5563db7e3a3bb46e3412cc1e337d007e286305de183f5d5e042b81de03fa7b4df1b03fddf0b1436ddf5fcc6ddce86eeddae2572dd44ebefdbe0235adb4ac3addae1e332dabcacbbdab6ff36da067d68da025fd3d9e2caf7d99ad6ebd963f390d916e5cfd8fc9c9fd7c3a15ed753c3f4d749a837d71460e3d6a4388cd69e5019d676da41d5be2d13
  | 8, 10 => 0xffb3f673ff89d50dff652815ff257e59fee73185feceb7ccfe87aae0fe3ef46efe09dc14fdf7bd66fdf4a2a0fd1304b1fcd4c3e5fcbe9363fc4e4806fc453af5fb8cf931fb25dc2ffabb6945fab21684fa359d84f9d0f0ddf98cef47f8437cc5f8037aa5f7a272fef779aaaaf6b22f67f6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4c886ecf4b6683ef4643038f452118af42e45c1f3c7c120f36e4cfcf29bf981f1de1c4af179c596f0715766f071128beee28738eecba126eeb98278edbb678dedacebaced6973f8ed03ec8bece124dd
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c7c050a8c708d5a6c68acfd0c0a94172ba47a138b749d50ab40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce73ba4536017a485a0043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x101c400004350c008c00000000001084800194500e300000326a02460000650c1048c000060a808698000000058c1200001820101c6020016015038c04000002a07103800000080a200001328a00460200304c0028c000000004091000011930412300001320100c6020040016404c04004c804071808000000000005eca000b202803d943016435007b06082c602000000000000004ec1820b180803d930016305003b28002c80a007650c0590d40000000000000065d46002039000000000000001764c0058c1401
  | 1 => 0x2180b21a60000000d400881c004c82c209808011830402301002306098060200264d4008c04000a8040718000119058c13010023240824600004040a048c00008c004071800000025402207002306081c6020006881048c00004c804091808000603812301001b22081c6020000000028408000c81c09180001894050030000000000000020026015038c00000c9a801180001014000a300000000702440e000010140081c008c182409800000000000008000000b10240000304c0048c04004080407180000c103812300
  | 2 => 0x2306080c6020026416204c00008aa2860980800150500e301002928a1826000040016404c000000000090810000000002102000040301c60200460c1008c0000609a84098000118304c0300000008a18240e00000000000240086a184098000059058c1300001b20a01c6020026540434c000000000488810005935012301000008a81c40e0000000424408006081409180000d5350813000021a60a1860200000d404881c008c182071800019430412301001820100c602000280e048c00008c82c60980000c130006301
  | 3 => 0x1b24081c6000030016304c04004ca00071800010d430063010030286a186020062115038c000060804071800019443402300000b26a00460200460d5104c04006c882091808000203812301003028680460000460c1028c00008c98260180001844540e3010002a0a01c60000304c0048c000001014071800008100812300002020101c600000011403881c0000004091038000045002201001320b1826020030402048c04004c80407180001415010d300000000101c40e00264d4048c000000000000000000000000006
  | 4 => 0x326a0246020063501400c040060804091800000035002200001aa6a0046020045514038c04000002c6090080000304c0207001326a004600000080a048c00008c98203180801014000e300001b20a01c60000434c1430c00004c82c80980800c10080a300002000501c6000000806048c040080a00071808011835481300001800b182600004350c028c00008c28a6098080181424023000020240a006000040402028c00008aa000718000115450023010020260a00602000080e048c0000c6a0207180800c1058c0301
  | 5 => 0x182409806000063501038c00000000006884001814350c300003028601460000064d4008c0400c02120718000101305003000010207024600000010d43081c0040a8086980000c103812301000000000000e0045514204c000060a8086980801182040e300000008a0044000043016434c04008aa28011800005945002300003026280460200614c1300c04006082c6018000119304123010022a8a01c6000036481048c00006092a0118080115450c1300002028000c6020006914304c04006080c07180801814300e300
  | 6 => 0x8682440e00000020188040000000070838000005901200000000a01c40e0063501400c00008081c09180001804340a30000302868046020006914304c00006081407180001944348130000232609806020051514304c0400c09920118000189304c0300003008a81c60000254c9008c00008c9820518000000454c0207000000000420e0050540434c04008c90207180001010280e300000344081c6000006416434c00006080c09180800d535002300003008681c600004350c008c04004a9820118080118524c1300
  | 7 => 0x18020e0000101038800000021a051000000041402201000000a01c400000010104880400001aa01100800000500e201000004a804400000010c03880400001820910000000001001070000007024400000000a04880000002000310080000454c1201000008080440000000c1038804000022a071000000043412201000000a81c402000010d43080400000aa601008000000812201000000a0244000000115038804000018203100800000010c107000000002420e0000115008804000018260100000000080e201
  | 8 => 0x8a98a402000014c4048040000182601008000030441201000004a804402000014c404800000021807100000004300a200000008600440e0000101304800000021a01100000004500e2010000080a0040200000c0028800000020a86100800000540e200000000301c402000000a038800000028064900000003140e201000004a81c40000000140488040000000868838000040412207000000b21a400000011430480400001a8409000000035002201000000020220e000010d430800000001c09100800005010d201
  | 9 => 0x2081c40200001153248000000282861000000043412200000006480440000001153048000000202801000000035500200000004aa0040000001000088040000218031008000043402201000008681c40e0000000008400000000060883800003041220100000a018a40200000c102880000002120910000000505092000000084804400000010102880000001a809100800003040220000000808244000000100038800000022807100000004000a200000008a182400000010103880400000aa01100800002040e200
  | 10 => 0x6aa0040200000163008040000202031008000015500201000008a8044000000140424800000002c80900800004040220100000600044020000081048800000029a80900000005050c20100000a2a1840200000c00388000000102011000000031402201000008001c40200000c000881c0000180071008000001812201000000b212400000001630080000000aa0710080000454c0200000008a00440e000014131480400001a80910000000300122000000060a0040000000c940080000001800110000000254c0200
  | 11 => 0x20980402000010100881c00001aa011038000045402207000008a88240200001012048000000298849000000035441201000008281c40200000c0018804000021a01103800004340e201000004098040000000c100881c000019207100000003141220100000a021a40000000164348040000182011008000040002200000008690240000000d5204800000028082900800003040e200000008481c40000000c5304804000021a609008000045481200000006482440000001050488040000218011008000005905201
  | 12 => 0x84a02400000010c204800000018007103800003050c2010000084a1840000000c9304800000002c6490000000434c120000000a620a4020000145304804000022a6010080000404c9200000008000440e000010d404800000021807103800004300220000000a0992400000010d0188040000282869008000045081200000006a082402000001643481c000018009100800003048120000000829824020000149404800000029286100000000584120100000208244020000016314804000021a071000000035402200
  | 13 => 0x142000000000314404000000060880000000000e10000000000042020000000430404000000060080000000000610100000002022020000000434404000000064880000000010110000000000242000000000434400000000080080800000000e101000006082440e000010003881c000018286100000000501220700000a6a0240200000c004881c0000292609000000020500200000006aa0040e0000141434800000018280100800004040e207000008498240000000c103881c0000202609008000010402201
  | 14 => 0x100100000000020a202000000004840400000008608000000000c1101000000010220000000003004040000000848800000000041101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x300c040002c1409030000e090181c1007030040a04018080200
  | 6, 0 => 0xa09c4c251208c440c108803e1e0887438030d86832180b8582a140984802110803c1c0d
  | 6, 1 => 0x120f4783b1d03c72381b80c56361a8c46833188c8483118004602f170b4580c158a85228
  | 6, 2 => 0x29068a250180484a4f27134984b251242803240441847230e08a44219088240068fc7c1b
  | 6, 3 => 0x3399844653218cc4613017c805e2e89cb85b2c00cb4591109cb0222b91806032b154a853
  | 6, 4 => 0x229e0ee76181d4e834288586673099c8e270378e81e2e371b4d811358c4626a349a05401
  | 6, 5 => 0x43a184c851a21010031ca0c568240a00fe633f030fa0d3e140f67a3400c984c1a160f208
  | 6, 6 => 0x4161229047848d2723798406582c9dcda674723518410417d168a1585912621d220d22e
  | 6, 7 => 0x4d985342633961327a0698cc65c2c8ed30034ba592a94018ccae9307a48c0740d06c1074
  | 6, 8 => 0x6290e0a311a8806a12c92d409f4f14c74804ea70dc0c0a9f8b0231a2306833298310498
  | 6, 9 => 0x308a09a4c578f15cad1d915588e472aceeaa06135528c232a006a7459854c8a189614a2e
  | 6, 10 => 0x312dc74705b25cbe2701820b2965b250b0b54b9a168b342ab01e80069f8a0b2588205cb0
  | 6, 11 => 0x6230d4e2d0196522c23907c62c11a02006c03b88c3e615faf8020301af4e8bc5dae972b8
  | 6, 12 => 0x66091969707165944a0084ca8c90f8f136c81db1d8c0d172dc509862960063d3783cb263
  | 6, 13 => 0x17355a87769b49a29454b40c21f0a185164b1880c0203310c05638678515c566715074cd
  | 6, 14 => 0xdc2c00406db6583084411f94db4d926110c0346c16480346b98488d6
  | 7, 0 => 0x77bb806ed7638c06eb00ba84c2b75005d2e873820062473395c80371b89c4e17037dbcdd
  | 7, 1 => 0x7f3f45cfc1387df6fa6eb2c18f978be1eef6063cc28017abd1e6f2733c5c6142cb8002f0
  | 7, 2 => 0x83375c65859c18100381415381173c1206038098422588109203001209006b371b9056ff
  | 7, 3 => 0x7900c191670c56285989bfc071288822210f8141a1c1186bba190a13090c30b854261107
  | 7, 4 => 0x7447e3d1d8e18538018d83234e56f0203e038cbac02264c04428e88c1862f01898b81901
  | 7, 5 => 0x93c9a372570852032481c8c492215c3202f801804020c6ec8612016f381c12000821ff0f
  | 7, 6 => 0x8f96c0801b2c030659ba20cf33098dd12d124b1d1132cbda52f32c006571d954765328
  | 7, 7 => 0x75c99c1399c46e6f239b00636de9ac2e6933018d22ae7994c44930043a0b30f740525f2e
  | 7, 8 => 0x124f678b36ebc0485912004b13b80c98d13a08c41eb391580c021f8212cc31e089864611
  | 7, 9 => 0x65c74d0618a38456cb72181ba58a0c6d96e3a0392360398006613f9f32c11110ab742224
  | 7, 10 => 0x13cd410cb793a28ef29cba4b011a30b9bd3172d1402b39b8ac0344a1c04114279ca006b3
  | 7, 11 => 0x1254aa3501a53e9d4d823a002244c53272ea80d3218b3a5d29672a045256626a42ce6134
  | 7, 12 => 0xab982acee15bb67c2e0fb7566fb7f49c57558489dcae08ecc566b390d528a0170c25c753
  | 7, 13 => 0x89d723b5b01bea980159d6a9304ac851c95808c61eb0a0080df0142c480c10e01c4cc14c
  | 7, 14 => 0x3480eba2415986414c9d8b806b300c1e74038153418e012005bd23874c802240192c0259
  | 7, 15 => 0x158301964b2ba23ae859805c8f200d92371317005e5107558dd4240458a4961b057e815e
  | 7, 16 => 0xb405272b330ba249226f572cf667f4e4031b15ba9e73181bd0490f9bb9848246e961fe24
  | 7, 17 => 0xdbedc2459b2dff1b8ecae020100db64f6c59bdad623175a8c0e3b437699241a5a60d3a
  | 7, 18 => 0x1200e52b34ca60034c0fb8457556eace60ebb8dc0036e8db90c21f1a0300224123822932
  | 7, 19 => 0x9f3fe997500c420d7459b6dd208acc8422cb3056448f430c403e01b99829ef39c982e4e6
  | 7, 20 => 0x344e4115a87091f8239a32dbd79865c2f112bbb8de2e3bb42cc2e80632dd0afab3ce1e0c
  | 7, 21 => 0x65b9240086ec0e9a6330806b17b34b960061943ec3e14a9b8418cbbd4a8020c59b2e3659
  | 7, 22 => 0xc11afe0391cc9c0df15dfa02241380de9021a4fe0801018adc17d81832f90a0612818b3
  | 7, 23 => 0x15ba8072070030111fc0381b8e0adc18031b9f89c02b330030c3020180422f41594c1976
  | 7, 24 => 0x835220d0e01832d6b3b8e1246b34c38c573282d3c035f900061c038cbd00383adbff0581
  | 7, 25 => 0xc3e1aa4dd97376722b87986c898b7804035d1244c0385955820cb365badbadd6ec765325
  | 7, 26 => 0xb9e26da248d8063ab380b8c48b300830110fb82cef00315cd5cf2b84e225c2b06501d0cb
  | 7, 27 => 0x8780c4eddc64da61022c030222b71cfe6d271a0b8181476c6de601743fcc24bc5d10578a
  | 7, 28 => 0x15832271304090470359c74698e008315ee398b91660c91e0a1201c6ce019398a962acf2
  | 7, 29 => 0x65e42b4b3bb830c05889bfc490e2c00682e03443aace17087dd3327f330118970c868b8f
  | 7, 30 => 0x5b378180c30891e66115c3a04b67180dbc039338204e1045d9e76d01890c06131be2d414
  | 7, 31 => 0xa8a661e240441a1af5c9021def579be203404ce45d4cb7d4ca5b1b066064f0f6ece9fecb
  | 7, 32 => 0xc13aa622bca186f0f16f00e30e08216448588483167019440dc2b37ee4dbcde15cf6b408
  | 7, 33 => 0x7e50e0218c0474c35a2cc6ecf116f006d0e259845f10e120aec3959cd8c190f993a810e1
  | 7, 34 => 0x642ae98cc1d3166e30660c19817cb9c0797cb371d80380c75960101c0624eab780676dd
  | 7, 35 => 0x8ec6ec80c2c4e566013082002242cdb407717907e66fb79c1ae0f3b4d24020c79d89ba61
  | 7, 36 => 0x1c3cb261a9376acb377d93136f34e60480165be44863c2ace2110b08904811088069ef3
  | 7, 37 => 0x8dbfdc31dcd3a04603773b5320129da2e71300832d3486ed25e723c1b9f32e86ec8dd11b
  | 7, 38 => 0x59dd0b321c1960c20394c06db9c045beb3326f3d21ee300c75c373a5caadb9b80b86a0b3
  | 7, 39 => 0x15bfe02de90c82710cce9a8472006559e40c06658185981007213c7f87dc35674439d0e8
  | 7, 40 => 0xa63aa00b3a696006fd70d62f745a2b76a024801840323a9c52a2cbcf0304723793dec61f
  | 7, 41 => 0x31b89bb8587dfc5c59b5006174c30832080c08b90b00187092d5220880f2f4406429e50e
  | 7, 42 => 0x745b316e3c2160482e1261637888dcbaa8e6b6381ed390667cb20113986eb71a2805c061
  | 7, 43 => 0x9286069647ec7411294e184b34cd0612990123404a60800acd970106162bf4c318916601
  | 7, 44 => 0x9cd8806f3bc0ba937975abc06f200be4b0ed743c810dd80c3dc527298321603c70201861
  | 7, 45 => 0x700aedc0374542262e89409f20cb632c182685005bb1b019860d677be8538f1783c9dd26
  | 7, 46 => 0x11c16f4019007cd203d14f049038e80ddab3a507e3341c04daae349748dc2606ebb23a01
  | 7, 47 => 0x98c6ec808a88533c6300abe276da6639f71379b2c562431d32e0038ebbdf06012186e1a3
  | 7, 48 => 0xa455c10cbbbbcae8e4126663b0271da806e0adace1268599624789b5004a70180e25c8ea
  | 7, 49 => 0x8d820102b8338d973070c884e08bb66df13ab41a21d5b84b765b51908072ef4833d4c310
  | 7, 50 => 0x65c3c06f77bcbdd803c0093491dc44f23ae30f831fe0c1587c48ff6ec8ebae4988221380
  | 7, 51 => 0x34c12d51e5b49a50e1702624731d3561bd3591caddfa5c34a6c75608bff1608123e03f1b
  | 7, 52 => 0xd441a3b0b5b3a9eae271b8a0c0315831c6e0cac2403a7a238e9907c15869808018ac4928
  | 7, 53 => 0x7cb81ef67784060cb33083049372cea5fc5888030074c8dbee36015980430f765cef2a46
  | 7, 54 => 0xa4d5b329cb7c4e1daa1a4c5dd0dbd4d0480c59986150f25181fd1a89805c6ff59b964811
  | 7, 55 => 0x7d46e1d812cbc802034e46aa814818069e010fe65e750a7c943e148c3e43efc8340848de
  | 7, 56 => 0x9c0acd2610fe8203231a530c0b391c0a0d1f7a03138cb7bdeeaf62045256760bcb2de403
  | 7, 57 => 0x8cb2e26246580df7052cbcd96e870b7410ff8b2cdc18e7180e5352061804921b1cf6b8de
  | 7, 58 => 0xa558030a8ad25cf739cd46376078416bd2f774066f5d00e80d2dd12032532e876adda1f
  | 7, 59 => 0xcbbd019280a6b4033b93385c0dd1a02011098ecd806e06e5442914d65a01190718221f0b
  | 7, 60 => 0x9d0903ef4b46a2d324d4cb596596f6ba611b8843e410406578062471bf9cd029ccf6375b
  | 7, 61 => 0xb7514100c7338dc0037b3aa6e248db75d11b8d80ef06101c6dbceac03cc190f80981bacb
  | 7, 62 => 0x9cb2d6603a66829669a55c5e72abbbadeecb750475edd87d4f16f40880dba0ca880456f0
  | 8, 0 => 0xde6fb79bdde0ac19bbdb6e967b959ee36fb5d86da07b5da6cf61b2018066461d96c76001
  | 8, 1 => 0xe22cc49bed803057c271ef381bbdb00787bbdd2cf84cbe0edf7dc059ede65b000eff73b5
  | 8, 2 => 0xe06ff6bb0daf1f8860daef85624e370f7fc5e103010e3d900787bbd96ef67bbd96cc56e3
  | 8, 3 => 0xee366b31242780cbd8ec76fb3997177dc600ee378b3d8ee78cb3dc71b72f4dcf0791c0
  | 8, 4 => 0xde2cf67c659ecb8dc0d982377c7d9f1f8fc69898665c5dfef777bfd818783bcdbf0457b7
  | 8, 5 => 0xe13778c01e0b2dc9b9da185c7c1e17077fb1df37761c6d832dc801e370387bddb71f70dd
  | 8, 6 => 0xee777ba59efb7ccbda4c76261d870803b5996cf6db6d9ecf61311580765c6d8f196601
  | 8, 7 => 0xde6f39103e270f7cb3daeedff32db7205601dc2cf67c29971784dd81f137ab301ace13bc
  | 8, 8 => 0xe36cb77ba15b2f91b0ddf1f74b3daf0197b0dc4cb8ab3e1ccb8bbcdfccb6fb381eff85bd
  | 8, 9 => 0x7a09019bc306c379c1dcf1390e3066ef75ba00ed011c6dc6f76bb0718236fbd0080781c0
  | 8, 10 => 0xddf1b8cb3e36d21208e22cf79b3e2acf69bce0cc9e8b39971665c59971567c7ddf1f89bc
  | 8, 11 => 0xd871e65c8e02cf6f32d86c664b3d83776ee3e06f779bf59ef767b1def0f8801e3ed967b4
  | 8, 12 => 0xd871b6db6dcf200203df6ef83c67a70768b3da6d36bb6d98200709ddecf65b2dbf2377b0
  | 8, 13 => 0xd998767b0de00c03c6e170b63c6308078601d8ccb6db3d8ccb7d32df6ef75c200f2056ff
  | 8, 14 => 0xdc18596e4da72390b36ef2377b8d86ef75bbe1ee849c459eff61b09971403c4d880403b3
  | 8, 15 => 0xe171d67bd59acf7d3100f0769b5e171f6eb3dc3ff6d32ddeeb89c4df6e36061deacf6dba
  | 8, 16 => 0xe30078db89971781c4060af77b7dbef38c01e36d1c7c759f1c5601d9ecc0201ddf1379c8
  | 8, 17 => 0xd970f66cbdb00773b3def236fbed8acf6bbbddf0c07bcdc71665033080765c3de71807b7
  | 8, 18 => 0xbd213c6e06f167c7d8ec773c071805bbc6e44cb87b0daf1cc3bb59f0c11b06ef1b8c60
  | 8, 19 => 0x15b938732599876132e2b9167bc71bff76dd00ee763c2de6c003c6df42780b35980c03b4
  | 8, 20 => 0xf1019bc98ef807b200ef403b3ddeeb77bae09876c2bd86c364017feef75c3dfb7786cb
  | 8, 21 => 0x1bae27078861dcee77a2400ec05661da6cf91c2066d778b3
  | 9, 0 => 0xb3158acc22b30984c22b158acc261308ad66b330984562b158ac562b59984c22b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 6 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 8 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 134 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 134 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 340 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 340 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 164 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 164 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (12250629856830945520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129349__k11_aux

theorem PEqualNP.Outside.V_meta_129349__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250629856830945520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250629856830945520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129349__k11_aux.upper, PEqualNP.Outside.V_meta_129349__k11_aux.lower⟩
