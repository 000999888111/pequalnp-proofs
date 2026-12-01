import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111040__k11_aux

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
def goal_60 : Nat := 0xfff0f00000000000fff0f00000000000fff0f00000000000fff0f00000000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffffcccccccc000000000000ffffccccffffcccccccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ff00000000000000ffffff00ffffff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffcf00000000000fffcf00000000000fffcf00000000000fffcf00000000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffa0ffa0ffa0ffa0f000f00000000000ffa0ffa0ffa0ffa0f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccffffccccfcfc000000000000ffffccccffffccccfcfc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffffccffcc000000000000ffffffccffffffccffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00ffffff00fff0f00000000000ffffff00ffffff00fff0f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0ffffa0a0f0f0000000000000ffffa0a0ffffa0a0f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffecffecffecffecf000f00000000000ffecffecffecffecf000f00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffececffffececfcfc000000000000ffffececffffececfcfc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0ffffffa0fff0f00000000000ffffffa0ffffffa0fff0f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffffffccfffcf00000000000ffffffccffffffccfffcf00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffecffffffecfffcf00000000000ffffffecffffffecfffcf00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 44), (20, 52), (24, 56), (28, 60), (36, 44), (36, 52), (40, 44), (40, 56), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 20, 24, 28, 36, 36, 40, 40, 48, 48]
def r2sG : List Nat := [44, 52, 56, 60, 44, 52, 44, 56, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44135892923436]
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
  | 0, 0 => 0xfc30e3343b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaeb757b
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_114
def pairsG : List (Nat × Nat) := [(2, 66), (16, 80), (18, 50), (18, 82), (34, 50), (34, 98), (48, 50), (48, 112), (64, 66), (64, 80), (96, 98), (96, 112)]
def r1sG : List Nat := [2, 16, 18, 18, 34, 34, 48, 48, 64, 64, 96, 96]
def r2sG : List Nat := [66, 80, 50, 82, 50, 98, 50, 112, 66, 80, 98, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [105699953758274, 105630999396944]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

def isoMv_120 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_60

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (36, 44), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (96, 104), (97, 101), (97, 105), (100, 101), (100, 108)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 36, 37, 37, 40, 40, 41, 41, 64, 65, 65, 68, 68, 96, 97, 97, 100, 100]
def r2sG : List Nat := [69, 72, 73, 44, 76, 45, 77, 44, 45, 101, 44, 104, 45, 105, 72, 69, 73, 69, 76, 104, 101, 105, 101, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [106709087759432, 45240522459180, 106709153237061]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000333300000000cc000000cc000000cc000000cc03030000030300000303000003030888800008888000088880000888b333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 48, 52)] (by decide +kernel) (by decide +kernel) low_114

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040404040404040404, 48, 50)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 40, 44)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_117 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 64, 66)] (by decide +kernel) (by decide +kernel) low_109

namespace S_119
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (5, 69), (6, 70), (7, 71), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (64, 66), (64, 80), (65, 67), (65, 69), (65, 81), (68, 69), (68, 70), (68, 84), (96, 98), (96, 112), (97, 99), (97, 101), (97, 113), (100, 101), (100, 102), (100, 116)]
def r1sG : List Nat := [2, 3, 5, 6, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 65, 68, 68, 68, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [66, 67, 69, 70, 71, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 50, 98, 51, 99, 52, 53, 101, 54, 102, 55, 103, 50, 52, 112, 51, 53, 113, 66, 80, 67, 69, 81, 69, 70, 84, 98, 112, 99, 101, 113, 101, 102, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [54045208240690, 106752237654085, 110046477504834, 110163248107572, 54045254631986, 106752069747280, 106735057653826]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1b22763f
  | 6, 0 => 0xeda32f29da5fae86d3ddc970ce0f893164980b295b711ee3
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff00aa00ff00aa00ff00aa00ff00aaff000000ff000000ff000000ff0000ff000000ff000000ff000000000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ffff00000000000000ff0000000000000000000000000000ff00ff00ff00ffff00ff00ff00ff00ff00ff000000000000ff000000ff000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x5321c065b32106a753216953210673218067653206
  | 7, 0, 0 => 0x7532106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xff00ffff800001c1cff367fff60000fc007ffe00000fc0000000e0e003f87f81c000003c7f879b1c1ce33666656ffff000000000
  | 0, 1 => 0xff00007ffff0000fc00000000000fffffffffffffffff80000ffff03ff8001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffaaa80bebeff7effff69292fd5afffe09292fd5afffe0e8e84bf87f81c454527c7f879b3c3ce33666656ffff92a55557f
  | 0, 1 => 0xff00005557f9200fd5aaaa8000006d5aaaa80fffffffffffff6d6d02a50001f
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
  | 5, 0 => 0x26c13547
  | 6, 0 => 0xfee325e5e1bfe3c0cf173baabbac441f66c2c4d14c026c32467828751c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1a65
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (36, 52), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (68, 69), (68, 76), (68, 84), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 65, 68, 68, 68, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [69, 72, 73, 44, 76, 45, 77, 80, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 44, 52, 45, 53, 101, 44, 56, 104, 45, 57, 105, 52, 56, 112, 53, 57, 113, 72, 80, 69, 73, 81, 69, 76, 84, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [54052787596344, 106777873500240, 44410585564488, 110163248107572, 106777872713797, 106778007720008, 110076342121556, 45239716295724, 54035675098164, 106812232452165, 110076542603333, 110076408383557]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 2
  | 6 => 33
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa817f4782b49ca5f
  | 6, 0 => 0xea411e8dce189fc0c57e3c9cbc615c1cb5cae217b4cbf2f7b48576d7b16677a1a0e1cb029d952cbd959baac0800636177df7bdbe78a78b39731587a77216988767216d8a668cf68366467a636005453f5b719aa5523c8d014861583d47966a0c44bcb20b4022414e3cc3300e3b42634e3312b03123d79c131fd7840e09a8cf5e08930b1b
  | 7, 0 => 0xf2c48082f0619e8fce189fc0cdd223a0c3e03a50ab927ca7aa938d87a916c3b298823a3f8b6345508b1f343273bf584e7225d74b66f7d17c5c5491135588ceb150560ced328aca9e159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc033330000333300003333000033330000c0c0c0c0c0c0c0c0c0c0c0c0000000033330000333300003333000000000000cc00cc00cc00cc00cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000cccc8888cccc8888cccc8888cccc88880000000333333330000000033333333cccc8888cccc8888cccc0000cccc00000000000000000003333333333333333cccccccc00000000cccccccc000000033223322332233223322332233223322
  | 0, 2 => 0xcccccccf3333300333333003333330033333300cccccccccccccccccccccccc000000033203320332033203320332033203320cccccc0000000000cccccc000000000111111111111111111111111111111110c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0003333000033330000333300003333
  | 0, 3 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333222222223333333322222222cccccccccc00cc00cccccccccc00cc033333333333333330000000033333333cccccc88cccccc88cccccc88cccccc8b3333030000000003333303000000000000044440000444400004444000044460202020202020202020202020202020
  | 0, 4 => 0x33333333333333333333000033330000ccccccccccccccccc0c0c0c0c0c0c0c33333333303030303333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18314101440c20405
  | 6, 0, 0 => 0x61c230039895861c200e701518204f0180289187051601518714101805461c144060091941c2018024709240060131870810180187092300600918144f01802481c240060091823c039803461c230060092c61c201802891881c26
  | 6, 0, 1 => 0x61c204c018024d18744060061c205c01802861c204c60061c260c01895861c260070096c61c201806861c204060090813d0018018204f300601518308101801870513006009187099018028918204f600918260f01801870815c06
  | 6, 0, 2 => 0x54d1870806
  | 7, 0, 0 => 0x9187081018028918708160091870980189187842040701518708101802460813c062461c204c01c02461c1440680918708101c919f1c2040700918708039952461c2040778918708101c02461c248060093461c2019d2461c20407
  | 7, 0, 1 => 0x24d18708101c98861c204070061c204c01895861c20407
  | 8, 0, 0 => 0x2461c20406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0x3f07f81f80003f001fff80e0e0000f8000000003f00000000000003f00000038380003fe1e791c1ce38e666597fffc000000000
  | 0, 1 => 0xfffffc0f807e0470700000000001c1cff8e7fff9403fc0001fffff1c1cfc007ffe000003fffffffffff00ffff80000070738ff9ff97f
  | 0, 2 => 0x7ffffc0003ffc1ffffeffffffff80000000000ff9ff87f0000fff00000038f8c71c66669a1f1ffff007861bfffc0ffe0007f
  | 0, 3 => 0xe0e003fffff9fffc73ffff99965ff00ffffff81fbfffc0001fffff1c1cfffe7fffff8003f03e00000e3e300718000680000003981861
  | 0, 4 => 0x3fffff001fff80ffff000ff879e7ff83ffffe1e79
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49494bf2ff81fa4a4bf495fff80e4e4249ff879e64a4bf495fff8049494bf2ff81fb9390927fe1e793c3ce38e666597fffe4921555d7
  | 0, 1 => 0xb6b6b40d007e04f0f2082111145bebeffaf7fff9403fc0001555d7bebeff2d7fff140001b6deaaa28ff00ffffaaa8a1f5f7affbff97f
  | 0, 2 => 0x36f6fffdfffffefffffffffffffdb5b5affbff87fdb00fff7aaa8a30f0c71c66669a1b1bdb60078619b5b40b6a0007f
  | 0, 3 => 0xeded6ffffff9fffcf3ffffbbb6dff49ffffffa9fbfffe4921555d7ffffffffffffffd803f6feaaa28414100508000689090823981861
  | 0, 4 => 0x3fffffdb5fffd7ffffb6dffd7fffff93ffffebe79
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 5 => 2
  | 6 => 53
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6d204b4714491f3c
  | 6, 0 => 0xfa09d4bdf56a379cf23c4207f11d51c2e269e89cd5ff1043cc8fa5d9c3e03a50b59ad30ab598b56bae2f43c7ab927ca7aa938d87aa2f3cf5a07f801a98823a3f96a7afdc954d41449245cfde8b63455080347c967f358d767e417bfd7d9a8d1273bf584e6fc6b7e669ef4133663b838f5e11e71a5c5491135a72ab8546e102344596fb264406d36a3bdbc5ec328aca9e3178ef1d30f691022c07dfb32819b15527d1060b2516073023fd6e6c2253daa82034d4b71a3d0cf5159f1e9e0c33af110b3484ef09dd871f072cca8d04958a0f00cc62f9
  | 7, 0 => 0xbdf27411bcf88b7e9b78a86890b8d5e99041d7e28bf79fb687b8ef6b7f48a6dc68cbee9b62c57de85d899d49459f7b623979f2f73012a4f71a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8
  | 6, 0 => 0x2c046161925a25c0d3303044
  | 6, 1 => 0x5869860b2cb651
  | 7, 0 => 0x2136c9813413
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 50), (34, 98), (36, 44), (36, 52), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 52), (48, 56), (48, 112), (64, 66), (64, 72), (64, 80), (68, 70), (68, 76), (68, 84), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [2, 6, 8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 48, 48, 48, 48, 64, 64, 64, 68, 68, 68, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [66, 70, 72, 74, 44, 76, 46, 78, 80, 50, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 50, 98, 44, 52, 46, 54, 102, 44, 56, 104, 46, 58, 106, 50, 52, 56, 112, 66, 72, 80, 70, 76, 84, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [52940474821684, 110115180138562, 110080652755536, 46343506113580, 52958629741106, 110080820400194, 110080652231240, 110080719734864, 53206695690832]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 51
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x223d906c
  | 5, 0 => 0xf8d31276ddfd7dd5d62c684774cc712c45ba33630c139f21
  | 6, 0 => 0xff3ced07fdfd1678ef1d8f74ede55015e34912d9d8f050b9d53f521ecd0e7d64c8311f92c81f5624c3a3c821bf1ea4f5bd01454bbc4c7f38bc3ab5cabba8325cb9965a73b7ad71a7b6213bcdadb1ba19abe7c392a79d8168a419e32196f9e7278c75936088e6c6877eed980b77c76deb6b69b9de653b719e5de930955a470a1d582d3f12581b75a45204903b44f65daf3fbeb21a3b1591c8365b9890352423e134d948f5308c5e952f2285752f0393302cc3c198233de51b21e39736194f89780bd32a630882b917017a20cc
  | 7, 0 => 0xfb022fceef1d8f74e20f5ce8e1fd937add5a9d66d37497c9caad8994c9dcc0d19f0900429ea5623e9629d1cc91edaff88ed503768afe4f4e77c76deb63fab46e635d6ed154c670e04900c2cb45cf79b5407e18383b20f4e134e3af23183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414000000002222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155115511551155115511551155115512aaaaa802aaaaa80282828002828280055555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaab41414140000000014141414000000002a802a802a802a802a802a800000000055555500555555005555550055555500aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555400000000015555540000000002828282828282828282828282828282855550000555500005555000000000000
  | 0, 2 => 0x22222222222222222222222222222222015401540154015401540154015401542828282828282828282828282828282800000005555555500000000555555550000000000000000aaaaaaaaaaaaaaaa00015554000155540001555400015556aaaaaaaaaaaaaaaaaaaaaaa8000000055555050000000005555505000000000
  | 0, 3 => 0xaaaaaaaa00000000a0a0a0a00000000155555555555555555401540154015402aaaaaaaaaaa80002aaaaaaaaaaa800000000000000000000505050505050505aaaa000000000000aaaa000000000000000000000000000000000001555555540088008800880088008800880088008d5555555555555550000000055555555
  | 0, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0155555555414141415555555541414142aaaa2222aaaa2222aaaa2222aaaa22255555555555555555555000055550000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555111111115555555511111112aaaaaaaaaaaaaaaa82828280000000005050505000000000505050500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x81ce14051031c11406008349140510c0c22c0600a0c224050081c61405
  | 6, 0, 0 => 0x31cb15401801031c964060031c915801800c725750060110c71850184303089140710c0c72c501c04c40c915660041ce15201800c7155500601310724549804431ce14060100c724501801081c914060040c73c501802831c91406
  | 6, 0, 1 => 0x41c95d201804c31c91546004303089018010715548060110c715501801031c570060131031ce15800db1ce14060031c915401800c73c5500600408725201800c915650060031c915a01801030872c060110c21c901801c91525006
  | 6, 0, 2 => 0x3087254018010309e2406011207245018010915648060040c784501801032c558060110c915601801031c5800601310308725801031df14060041cb1520180447245480610c0de24501c010325758060031ce154018075b1c91406
  | 6, 0, 3 => 0x44334914060131031c555801072454806
  | 7, 0, 0 => 0x9840c724501c40db1c914071250c724501c010308724060031c915401849031c9140710c0c724501c01031ce14060131031c915848c31c914071031c915201e21031c914074440c724501c40c21c914071031cb24501c01031c91406
  | 7, 0, 1 => 0x40c9156018010724548060040c72c501804431c914067440c724501c01031c95c061031c915401c01031c5540610378724501e71031c91407
  | 8, 0, 0 => 0x1031c91406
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
  | 0, 0 => 0xfc07f80fce38003e0000000000e39e666cbfc0ffff800000000f0007fff000000ff9ffe6ff00000007878f0fff0000000000
  | 0, 1 => 0xe3f003e7fffffe00003e0000000000fc0000000000ffc07ffffcfff003e7878f2000ffc0000000e38003e7878f2000f000000000
  | 0, 2 => 0xffff1c6199934ffff03f807f031c7ffc187870d03f00007fffff000fffffffffffff0fff8000fffffffff800000e00f03e000000
  | 0, 3 => 0xfc0003e000000fff0fc07f80fcfc0ffffffff00000ffc187870d000f00000000000000007fffffffff006001900fff00007fffff
  | 0, 4 => 0xfc0ffffff80fcff8fffff878f2000fe39ffffcbffff0007fff00e38f03e7ffff2fc0ffffe666cbfff003e0000001c0ffc1800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4924fca7f80fce38227e7878f22491e39e666cbfc0ffffaaaa50924f494ffff006db5ffbffe6ffdb6ab5e7d7dfcfff89215555af
  | 0, 1 => 0xe3f227e7d7dffe00227e2828504924fca7f80fcdb6ffdefffffcfffab7f7d7dffd80ffdeaaaa50e38227e7878f2924f494ffff00
  | 0, 2 => 0xdb6e1c6199934b6db035807f031c7dd8187870d03f00005555af00076deaaaa506db0b6b0000ffffffffffffffff00f6feaaaa50
  | 0, 3 => 0xfc0ab7f282850fffcfeb7fd5fffe4ffffffff500005480828200900f494aaaa000000000000000924a004001900fff89215555af
  | 0, 4 => 0xfd2ffffffaafcff8fffffafaf2b6dfebdffffcbffffdb5ffffaff3cf6fefffff2fc9ffffeeeedbfffab7f7d7dff1c0dd81828200
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
  | 6 => 50
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe88bbd28
  | 6, 0 => 0xfb022fcef0d81135ed991790e271f92fe20f5ce8e1fd937adf64ab5bd37497c9cf097fc5cae4530ac9dcc0d1affe837baf2c833eae5a0ed7a61d5513a44baa91a0a3878da091be1f92cb13f68bcd310f8afe4f4e8870eb768329b9df78a8109f7829dace74da41bc721a0e6b712011f86bc819306806fd8b66e4770a5ef32e0459c88df7556cd20e54c670e04900c2cb47d0e34d45c536f53ffaa2fb3ae8338a321fc6b124038aed20b6c2f51c041e2e162fb28f161de92114e06d24135a9b850794ed700114de3f
  | 7, 0 => 0xffa47019ce630649ce5d6c26c4b9451abe7047f6afb03a38a95904f9a6db65159eb586be8a8e20287d931250743552236b3ea21160b05f565f44859744996c482faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x80001000030000000008000040002000010000c0001a0882000040000800010000080001000080000c0003000020000a0001400030000300006000040001800030000200000000100003
  | 6, 1 => 0x3000060000c0000c000180003000080000400020000500008000140001800060000200010000100002
  | 7, 0 => 0x400008000080001800010000600018000300003000080001000028000600002000040000000010000200018000200001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 5 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 51 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 51 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (5, 69), (6, 70), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 52), (48, 56), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (64, 66), (64, 72), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (68, 69), (68, 70), (68, 76), (68, 84), (96, 98), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 48, 49, 49, 49, 49, 64, 64, 64, 65, 65, 65, 65, 68, 68, 68, 68, 96, 96, 96, 97, 97, 97, 97, 100, 100, 100, 100]
def r2sG : List Nat := [66, 67, 69, 70, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 98, 51, 99, 44, 52, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 50, 52, 56, 112, 51, 53, 57, 113, 66, 72, 80, 67, 69, 73, 81, 69, 70, 76, 84, 98, 104, 112, 99, 101, 105, 113, 101, 102, 108, 116]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [106838136868930, 54044298193972, 110080669074248, 110163248107572, 54045208240690, 106786496201285, 105665610862914, 54045254631986, 110162273780336, 46343522956588, 106820961055330, 106769250858064, 54062386004530, 54061410954296, 110080736576336, 106820855941221, 47447329485868, 110137478301740, 106820957130853, 106735057653826, 106786429485649, 106786597654601, 43014923243564, 54061411085368, 110115196981570]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 92
  | 7 => 451
  | 8 => 309
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb1e175bd5853760b3e9e8eb016a60b93
  | 6, 0 => 0xb5f281ebb57adba9b226305cacec96c2aa70ce3ba991891fa6b3a0d29edda0ae9eb99d4c9c413f1593c92281922431758cf978fa8cdb9e198a1d07bf82bf0d2280a051e9802c4cb77c7971a77831ff8a77029ed171fb035871d3a6b16afc370d69d7bbb06011e76f5fed4ab25fbb1f2155369bf3517a60b45109a21c506ee4e2503ff97b4eddff1b4ec126b24a219f00494c1100494bb9c648dcd5673ea006823e1017ea3b5c9d6238c03bc93701c371350e314131561b9b30fad6032ec17a0f2a2b817027f1352c27d868c427bc19fe27ade2c5233fc2ea222addf11abb6caf1845a6ff17f2fae413ff925e101026180c28f2e306c9c9e1053075ed037989fa
  | 6, 1 => 0xfb79956df8ee72bff8434908f5d777b1f0bb826eee613874ea85c2f9e95a8b67e8a61a1fe55bd21be05f2417df4548b4dca00d6fdab18f2fda99e5c6d4c79df7d2dc548dd12d4ba0cca05387c777da48c564f4c9c34242c2c2d692f8c152f812bf5bf8d9bea9daa5b973f8f8b746908a
  | 7, 0 => 0x21583e712039438d200418631fdd55ed1f672f631e502afe1df8bd821c8bd1f21bf5e1041b27198519fed26a199cc2f1190ee44f18cccf8b162a77ff161ca6fe15e1007b157ef98f14e9bf2214e1ea7814415da41385109f131cca321311b1361300b68012f6107c128fd10212733d501248e20b12097fe111fd0d52115b7150114b539910c2f505106f59aa106115d610322a6f0f61dbe30ef3b7fd0ed57a440e9ae28d0e150fb00d3bfd930d0791e90c7fb08e0b9faaee0b6c7e5f0b37ca8809e815d9089a90f10882b97307b3f6a5075d9898074c739406e6f51a067fba650453a7160407a16f03e2399002225ac9019fb1c70187ef9600bd3370003959e7
  | 7, 1 => 0x42870bdb420dd66b417fc0944141bd0540f8443e4043e3eb403503d93fd9770d3efdd7d53c52b8163b869eb03b3596cf3af7f12a3a9c9a1239f86e1c39f7a7f639f0b0df39b6d15138a5bb7e38087fa7377e238236c2c6103646319235e053f135b2263135a094a8357a787a34e13b4634dbcbf63404af5f33153461328181fc301c95bc300cc5472ee83a8a2ed47f692e5c60432e5488252de1a7bd2cc663a72bf013192bba257a2adb17f52a87cd212a77c53e29e3487528d3909a289969d02877ab41282d8327280be9ab26e7b34a2634f4c425b64e9e251ff9a024b8a5df24b385cf246cacb82457c97323daaaca23521d5a2304fb0d227264d22246f047
  | 7, 2 => 0x6ac1c57a6a32e2a86989366f6983ba1367f50e0766e94840657e19306566451d62fa3f29621c3cdc61e3f17d61b2090b6162e28e6149a3415ff310fc5f65922a5f57bf115ece81bf5ecd45525e84028c5dcb43395d35e8b75c13b8715b2f385c5ad20eb259e6eac659b9ca5159b96e77593190ac579d83e6575f8057563011c755e5f96d5578579b556ef3b3554d555f54398eca5429d84b53bb537552e18ab551a462024eddeff44daf738d4ca816894c83a5fa4c30b8a94aa16710498c6bec4915c234491308d948e7f53b48471d1648428f1e46eb99b445553f8844e8c85d43ff6b0f43dfeaf5439c06ff43947847437bfa0f434e2aa442b13e16428bfec1
  | 7, 3 => 0x93e5cbe991d10b019162ab0990fc68cc90faa9728f7116658ebddac68dc931fe8d8e92228c1c911a8b5022a48ab213208a26b63889b5f8108961984b886bb65487ef607b875bae16872e3f3d8723355086d2dcde848f9194847892e4833473b682b097ff817ed132809451948090e31c806297bd80564e057ebd748f7eb7a5447e738c597e12d1597e0913087d7fd5b67cea88a37bff4cd57ada7bf97a014e8c791a938b786ac26e77287da875fe78b875e4b2df73a42ebe73199b927318b35072b15712721be5d971cb5462716e1d207168a423710571fe709b34bc6e93a4626e1990e36de910696d3baa4c6cf2899a6be8a20c6b34f9f16b1685c86b04a419
  | 7, 4 => 0xbc5c52a1bbe8538dbbc3745abb570089bb424277b969ad54b91c7a6bb7d46b43b6925245b63d0ea8b60aaa1db5d52153b48a66c7b477e548b44c41a9b29ba3b2b272477ab265586eb11cd10cb0adb362ae536968ae454da3ae253d11acc4bd5cac65e7a8ac5bd2c7aaa5fc50aa85986ba94cbc5ba8984b13a7f17eeaa71d0a4ba6addebba605569da5eb437ea57dbc0da55672b6a500c3e0a4c2c051a47223b3a3ab0ca3a3542d3ca2feb719a1de1b13a1bba7cca10f9359a04e92ad9f07a1fc9ee5e36d9e1e2fe69dfb63cf9defee4e9c2486ca9c2198d69afabf3e9a552cae9a3e723998ab79d79725890996cdc567955b491394d56896946407ba944352c7
  | 7, 5 => 0xdc40dd8fdb8e0109db3e52f8db3629d6d9c529f5d969bdaed933b70fd92a8695d7e52bd8d72631afd6ea0f3cd5fe0f03d5a1bb13d486754ad3fd2036d3a420e3d37898bad34bb2d8d2d60393d2ccfe06d27a15f3d23122e5d200181cd15ac8aad045cd86d0298d22cf63b683cf007eb0ce58388ccd9838b8cd7f3eadcd2dcdf1ccfe52cecbfdee92cb761153cad384d9c96b3ee1c94fc850c945605bc8c84686c8b96704c748471ec5e19e93c577fa23c522a6e1c5186684c47e3942c3875499c3266220c1adadc5c17e92afc0c99b53bf83f7c1bf5c3e7dbf3e9b05be5276f7bdcc3644bd936379bd2f1e5dbcf52ed7bcc66409bcb84041bcb499b3bc6486b8
  | 7, 6 => 0xfd3e2716fc76de23fc5978d2fbccd141fae3dd1cfa6b5027fa0e9511f8d54773f8876c37f8718d19f7ae3510f76b5307f6d0cfe9f528bec7f4716e8af3950444f337167cf27eb5ebf264f621f21768ecf1b2a94df1b034b2ef189e53eea153a7ee893859edb1d2a7ebb707f5eb477ce2eaf94a64ead19e9beab89a10ea9f905bea7e268bea1ae388e984d8d0e954da0ae84ee637e823dc91e7788bfce6dac0d9e5d3c32de5abbc3ae5661d35e51e4202e47ce0d0e3e115d3e3a9e278e35dd3d2e34e41dae331f3dee268be3ce238a890e1e899f6e0f1482be0a04c60e02fe6a6dfc005fcdf6323addf089b28de50faa1ddbea2e1ddbba01fdd989cf2dd7740f2
  | 7, 7 => 0xffcfd077fe0248defdb139d8
  | 8, 0 => 0x411db98440cb005240bb73744005044c3ea9d6383e70b6583accaced39f7a7f639a40a0839a231d3394fb8b438b59803379bce513758d8c136f20d6736703f89360b263134f241283380ffa732c51390326090e231604e1430f8a7682e33970b2d121e5d2c6d94d32c54b4db2c0aa2cd2b0782742a23fcd82a134ad92603f20d24582c8420d44a151f1de2f31dd1b9f71ca7503e1c92f1f71a69146e1a19358c198c70731884162217beeb92168f19c11634e8be15ecdf7b155b1ffe14e4c638143b447a13e03d401363b45d13525e1412621fea10cf47f70f6354fd0f4b63b70dcbf8620b060931090539cd07e8d25007a8ecb8039fa6b501203cb5002734cd
  | 8, 1 => 0x705be07b6dc9ac696d7021b16b6945db6aa09af0698745fb694327da68d49d9f67fe436466a00faf6633c4bb65a3f96a648b31c7632f3cb562fb68196256236e619d587e6176ff9361437d3a5fe8db155fcb7c025edb5d4e5ed814615e46c38d5e2929975e10b92b5d220a4f5d16d8ca5cd9d4965bbbe13e5b5f44915b104e755b0a368f5abc8ed059e3bf5458afec95582b812f5627727b561caa3e54c7998a535bbafb52ffcd5b52f4ce4052da94704fd860234ef8d9b44cb7a8814c976bcf4b7de220493f1e6c48c49ed0488128734763d5124750e8494747e7a846a7880d454ab35b451c491b44542e9c443df1db431145a44272782d41bf3ebf4129e34b
  | 8, 2 => 0xa7451c10a6ccf1cda6132c8fa53e5d47a4a1cf37a2dc573ea23a47c4a22ad984a1f3a08fa1227608a0580e3aa01ea3699fdffdca9e57715f9d7dd3be9d74f3089d5b548d9cf57c319c702a6a9ac5a49b9a24df759a1ae87b971b78fa93ef512a93e1a1d09315886a918757d6916d453c90ca03d59016997d8fd5b8278e51afca8e3981da8d0962348ca08ee28bd5dd3d8bcc398189f41797890870db88d05816873abcfc873a781285d3cf8784554d618379858d8028538a7f4e6f717e29734e7dc3de7e7dbe67387caee35a7b6994847b4f81ea7adff66a7a014e8c796de2c7781bbe887761408c75ae762f746486df741abbac73d6544573c806ee712e11c7
  | 8, 3 => 0xd5712a83d4f48d21d49761c3d303e22ad2353266d22a196ad134612bd051f780cf7e006acf52a8bbce73224ccdfdc547cd05d474cb510693caa8a944ca5fb61ac95ae30ec954b4f9c8056c20c78ef939c74fc98cc6d9260ec6d80480c577fa23c50d2899c4c3a943c4852277c2938dd3c2797b39c24a4dcbc1c7c6d9c0a42be3c01f313fbf45b7d7be9151c1be102343bdbf2075bceb6dddbcd86f7ebca76cc7bb004d94bac266c8ba7e2584b8a6039ab7f3667ab78bf1b0b7304f88b6e81122b63c66bbb5582d9eb3a73663b3294770b2eae545b270e6dfb1835a13b12b8a76b0ba412eb0a24d24af22ab5caba938e9aba72f48aa0d147ca9334bbca86d7689
  | 8, 4 => 0xfe9888c1fe1aa226fe120a71fbb7c077fba678c4fb615ed6f9eda84ff8213c27f7e43a7df7705476f6968bb6f5fca222f5d284e5f589f083f57ed808f4eb2b32f43ab31cf2d80fa1f2301733f0a9276bef56e089ee4e9137e7a23e5ee7489cb8e6c9add1e6b6c017e60659a2e5439b84e4fa4eb6e4ee52bee3db6be9e144e1cadfb16006dfae7212df7e4a35df4c7c1bdf333469deea97d0ded08536dbfc84aadb9cc1d4db6181a4db194a79da67937eda3f81b9d92f797bd90dbaecd8bf007fd8233b4ed7e537bfd7db7475d7575791d64c5e49
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe35b233bdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8ac905a35aa83b7fa904481bd7be7163e6992b6f74d8b8bdc475dbbe836c21e2330be63352a92cbe429b90324227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f000000000fffff0f000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcececfcfcececfcfcececfcfcececffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000fffff0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a0ffffff0000000000ffffff0000000000ffccffccffccffccffccffccffccffccf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fffff0f0fffff0f0fffff0f000000000
  | 0, 2 => 0xffffffaaffffffaa0000000000000000ff00ff00ff00ff00ff00ff0000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0000000000000ffff0000ffff0000ffffffffffff000000ffffffffff000000ffffffffff
  | 0, 3 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ffffaaaaffffaaaaffffaaaa00000000ffaaffaaffaaffaaffaaffaa00000000ffffffaaaaaaaaaaffffffaaaaaaaaaa00000000ffffffff00000000ffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffff0000ffff000000000000ffffff00ffffff00ffffff00ffffff00
  | 0, 4 => 0xa0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffeeffeeffeeffeeff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ffffff00ffffff00ffffff0000000000fcecfcecfcecfcecfcecfcecfcecfcecffff0000ffff00000000ffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 5 => 0xffffffff00000000ffffff0000000000fffffffffffffffff0f0f0f0f0f0f0f0ffeeffeeffeeffeeffeeffeeffeeffee00ff00ff00ff00ff00ff00ff00ff00ffffaaffaaffaaffaaffaaffaaffaaffaaffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffff0000000000ffffffffffffffffffffffff00000000
  | 0, 6 => 0xffff00000000ffffffff00000000ffffffffffeeffffffee0000000000000000ffffaaaa00000000ffffaaaa00000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000330033003300330033003300330033
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffff00ffffff00f0f0f000f0f0f000ffffaaaaffffaaaaffffaaaaffffaaaaececececececececfcfcfcfcfcfcfcfcffffaaaaffffaaaa0000000000000000ffffffffffffffffff00ff00ff00ff00ffeeffeeffeeffee0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 8 => 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a0f0f0f0f000000000f0f0f0f000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffaaffffffaaffffffaa00000000ffffffaaffffffaaff00ff00ff00ff00ffccffccffccffccffccffcc00000000ffff0000ffff0000ffff0000f0f0000000000f0f00000f0f00000f0f00000f0f
  | 0, 9 => 0xffffffff0000ffffffffffff00000000ffffffff00000000000000000000000000000055000000550000005500000055f0f00000f0f00000f0f00000f0f000000f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffafa00000000fffffafa00000000ffffffff0000000000000000ffffffffffffffaa00000000ffffffaa00000000
  | 0, 10 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaccccccccffffccccccccccccffffccccffffffffffff0000ffffffff00000000ccccccccccccccccccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafaffafaaaaafafaaaaafafaaaaafafaaaaaafafafafafafafafafafafafafafafaf
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000000ffaa0000ffaa0000ffaa0000ffaafffcfffcfffcfffcfffcfffcfffcfffcf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffaaffaaffaaffaa0000000000000000ffff0000ffff0000ffff0000ffffffffffffffaaffffffaaffff0000ffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 12 => 0xffffffccffffffccffccffccffccffccffffff00ffffff00ff00ff00ff00ff00000000000000000000000000fffffffffcfcccccfcfcccccfcfcccccfcfcccccaaaaaaaaaaaaaaaaffffffffaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0fffff0f0ffff0000fffff0f0ffff0000ffff000000000000ffff000000000000
  | 0, 13 => 0xffff0000ffff00000000000000000000ffffffffffffffffffff0000ffff0000005500550055005500550055005500550000555500005555000055550000555500110011001100110011001100110011ffffffffffffffffffffffffffff0000aaaaaaaaaaaaaaaaffffffffffffffffafafaaaaafafaaaaafafaaaaafafaaaa
  | 0, 14 => 0xfffffffffffffffff0f00000f0f00000ffffffffffffffff00000000ffffffffccccccccccccccccfcfcfcfcfcfcfcfcff00ff55ff00ff55ff00ff55ff00ff55000000000f0f0f0f00000000ffffffff000000000000ffff00000000ffffffffffffffffffffffffffffff00ffffff00fffffafafffffafafffffafafffffafa
  | 0, 15 => 0xfffffff000000000fffffff000000000ffffffff00000000ff00ff0000000000ffffffeeffffffeeffffffeeffffffeeffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffff00ff00ff00ff00ff00ff00ffffffffccccccccccccccccccccffffccccffff
  | 1, 0 => 0xffffffffffffffffffff000000000000f0f0f0f0f0f0f0f00000000000000000ffffccccffffccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaff0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 1 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00ff00f000f000fffcfffc00000000fffcfffc000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000afafafafaaaaaaaaafafafafaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffff0f0f0f000000000
  | 1, 2 => 0xffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaf0f0f0f0fffff0f0f0f0f0f0fffff0f0ffffffaaffaaffaaffffffaaffaaffaaffffffffffff0000ffffffffffff0000ffffffff000000ffffffffff000000ffffffffaaffffffaaffaaffaaffaaffaa
  | 1, 3 => 0xffffffff0000000000000000000000ff000000ff000000ff000000fffffff0a0fffff0a0fffff0a0fffff0a0ffffffff00000000fffff0f000000000ffffffccffffffccffffffccffffffccaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000f0f00000f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaff00aa00ff00aa00
  | 1, 4 => 0xfffffffffffffffffffffffff0f0f0f0ff00ff00ffffffffff00ff00ffffffffffffffff0f0f0f0fffffffff00000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0afafafafafafafaf000000000000000000000f0fffffffff00000f0ffffffffffffffffffffffffffffff0f00000000000000000ffffff0000000000ffffff00
  | 1, 5 => 0xffffffcc00000000ffffffcc00000000fffffffff0f0f0f0ffffffff0000000000000000000000000f0f0f0f0f0f0f0f000000ff000000ff00ff00ff00ff00ffffffffff00000f0fffffffff00000f0ffffff0f0fffff0f0ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff0000005555555555550000555555555555
  | 1, 6 => 0xffff0000ffff0000ffff0000ff000000ff00ff00ffffff00ff00ff00ffffff00f0f0f0f0ffffffff00000000ffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 1, 7 => 0xffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000000000000000ffff000000000000ffff00000000fffff0f000000000fffff0f0ffff0000ffffffff00000000ffffffffffffff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaffffffff00000000000000000000000000ff00ff00ff00ff
  | 1, 8 => 0xf0f00000f0f00000f0f00000f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff00000000000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000f0f0f0f000000000f0f0f0f000000000000ffff000000000000ffff00000000ffffffffffccffccffffffffffccffcc
  | 1, 9 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0000000000000000ffffffff00000000f0f0f0f000000000ffffffffffffffffffccffccffccffccffffffffffffffffffffffffff00ff00
  | 1, 10 => 0xffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaafffffffffffffffffffff0f0fffff0f0ffffffff00000000ffff000000000000fffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000
  | 1, 11 => 0xfffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb030a0c0050b030a090050807060500504030201005
  | 6, 0, 0 => 0xf0209060d006001a19160e06006001e0302120600600140f030a0215600191d020e06006001c0b030a0e006000302010e1b006001a19021206006000b030209060060f18030a0e0017700160e06051100600140f0215060d600140f03020613600021206051100600030a0e0510006000f02010e0d006
  | 6, 0, 1 => 0x29030a0e0500600281f07060500600140f030227066000302260605006001916120605006000f030a250e00600030209061b0060019240e06050060023030a0e0500600140f0302220e600140f1f0706056000f020e0605216001e03160e06006001804200605006001f040706050060014030215061b6
  | 6, 0, 2 => 0x3503023406006000f02220e0d006001902330605006001419160e06056003203022706006000403023106006000b03020c06006001419021206056000b030e0530006002f030a0e05006000f0302012e006000b032d0a0e00600191206052c00600280302220e00600192b021206006002a0b030a0e006
  | 6, 0, 3 => 0xf030a0e3e0500700140f0315062c6003d1902120600600140f03023c0e60f18030a0e0039700140b030a0e056000f0215060d006000302220e1b006000f1f030201006001f0706051b0060f18030a0e003b7000f030a3a0e396000f023806050060037020e0605006000f030a020e366000f18030a09006
  | 6, 0, 4 => 0xf0302222e00600480302090600600470302460600600280302010e006000342021205006000f03020605456004403020e0600600190a02120500600030215061b006000f030a430e006001942020e05006004102120605006003d19160e0600600140f0302010e6000f0706054000600191606053f006
  | 6, 0, 5 => 0x280302090600600140f03023c1560008024c060500600190206054b006000b3d030a0e006000b0a0e050d006004a030231060060018040a0e05006000b030a053f00600140f0302090660014320302270660003020e0605496
  | 7, 0, 0 => 0xf2b02063f0d007000f03020e065200700281f024c060500700140f03021206057000f0b030a0e05007001432030206053f700180b030a0e05007000302510e061b007000f020e06500d007004f020e06050d007000f3d03020e3000700140f03020e1506700001902120605006000f020e05300d007002819020e06054e7000f03020e064d007
  | 7, 0, 1 => 0x285a020e0605007002803021206054e7000f3d03063f2c007002a0b03020e06007002903020e06050070014323d03020e067000f5903020e06007000019160e060500600140f5803020e067000f06053f2c0d007000f030a025705007001432020e06050d7000f030a020e560070003020e55051b0070054030206053f007000f03020e5305007
  | 7, 0, 2 => 0xf030206055f0070f18030a2e0e0500800140f03160e060570004032b020e060070003025706051b0070003020e06561b0070f18035d0a0e05008000f18030a053f007000f020e060d5e0070028020e060511007001428030a020e057000f035d2d020e007000f03022e5c060070028030206054b0070048032b020e06007000f020e060d005b7
  | 7, 0, 3 => 0x3020e5305650070003020e05301b007002f03020e0605007000302640e051b0070014633203020e06700623d03024606007002803160e06054e7000f2a0302063f0070062024606050d007000f183d030a0e00700140f03020e31067006160020e06050070004030e06052c007000f180a0e050d007000f3d0e062c0d00700032d0a020e1b007
  | 7, 0, 4 => 0xf032b660e0600700020e06050d65007006a19020e060500700281a19020e0600700140f3d0302063f70028032b020e064e70069140f0302063f700285803020e06007001432030a020e05700630f03020e06007000f030206683f00700140f0206053f0d7000f0367660e050070003020e06501b00700030206053f65007000f2a020e060d007
  | 7, 0, 5 => 0x2803020e31060070003020e061b005b7000f6e2b020e066f700140403020e06057000f186e0a0e05007002b020e060d1b00700140f03020e066d7000306053f2c1b00700140f3d020e060d7000f030e062c6c0070069140f020e060d7003d03020e0665007000f030a020e6b0070028030e06052c4e70054030a020e0500700032b02063f1b007
  | 7, 0, 6 => 0x140f0302750e057000f0374020e060070003020e0605730070003020e0605720070018030a0e051b007000f190206053f00700036002120605007000f71030a0e050070003070e06051b007000f7003023106007000f0302063f003b7000f032d0a3a0e007003d030e062c1b00700281e03020e06007000f6e0e06052c6f7000e06052c0d1b007
  | 7, 0, 7 => 0x69140f030a020e700283d020e060d00700140f03020e066c700140f0a020e050d7002a03020e061b007002803790e060500700000b030a0e0500600030a020e0565007000f033a0e053000700283d0302063f00700140f030a02053f7000f020e060d003b7000f03020e7805007002803020e770605700280206053f0d0070003020e060576007
  | 7, 0, 8 => 0x32030e06052c007000f030a7e0e05007000f7d030a020e0070014020e06050d1b700281902120605007000f1c03020e06007007c020e06057b0070032032b020e06007002803020e066d0070028031d020e0600700140f3d030a020e7000f2a03020906007000360160e0605007000f03020e067a007000f18030209060070014030206053f1b7
  | 7, 0, 9 => 0x1f024c06051b007002819160e0605007000f03020e068100700000f0302010e0060003020e060576657000f190a020e050070f1803020e06003b8000f030a020e003b70028030a02053f007000f3d03021206007000f580302063f00700280302800605007000f021206050d007007f03020e060500700143d03020e061b700691403020e061b7
  | 7, 0, 10 => 0xf022e06050d867000f020e31060d007000f032b020e85007000f4703020e06007002803020e06840070028192b020e06007000f3d03160e060070019020e06051b007002803240e06050070003020e061b003b700283d030a020e007000f160e06050d00700140f8303020e067002803020e066c00700280a020e050d007000f030206823f007
  | 7, 0, 11 => 0x28020e06058c0070028030e06058b007000f030a020e0039700140b03020e0605700140f030206503f700690f030e062c00700280316120605007000f0302068a3f007000f030e85052c007008903024606050070000140f030215066000f3d03022e068670028190e06052c0070360020e8806050080014030a020e051b70387020e460605008
  | 7, 0, 12 => 0xf020e066d0d007005803020e061b007286e03022e0e06058000f181f0a0e050070028031206052c00700140f03020e5c067000f6e03020e063b7000f03020e068f0070028038e0e06050070004030206053f0070028032b0212060070003020e0605654e700038d0a020e050070003021206051b007000f58030a020e007000f3d02063f0d007
  | 7, 0, 13 => 0x9103020e06050070028030206503f0070003022e06051b8670003020e31061b007000f0390020e0600700000f03020906006000f2a18030a0e0070003020e06056500700283203020e060570003160e06051b00700142819020e0605700043d03020e060070f03020e3e06050080004020e06050d00700483d03020e06007000f024c060540007
  | 7, 0, 14 => 0xf6e0206053f6f7000206053f0d1b00700142803021206057002803020e5c0600700283d03020e064e70092600e06052c0070028020e06050d4e7000f0343020e06007000f3d030a023f007000f036606053f007000f0302063f6c007000f9303020e060070092602b020e06007000f0a02053f0d0070028030206053f4e700140f030a3a0e057
  | 7, 0, 15 => 0xf0302980e06007000f5a020e06050070003020e066d1b007000f9703020e063b700030246060596007003d020e060d1b00700140f0302950e0670014630f03020e06700030e06052c760070003029406051b0070004030a020e05007002803020e5305007000f18032d0a0e007003d0302063f1b00700032b020e0676007000f3d0a020e0d007
  | 7, 1, 0 => 0xf030a660e050070003020e069a1b007000f030a020e6c0070032030206053f0070028030a020e054e7001428032b020e067000f035706052c00700149260020e06057000f030e06562c00700280302330605007000f0302060599007000f032b0257060070028030206055f0070028030a3a0e0500700142803160e06057000f18030e0530007
  | 7, 1, 1 => 0xf030a0e059e00700323d03020e060070003660e06051b007000f9d03020e06007000f6e0a020e056f70003020e066c1b007000a020e050d1b0070019020e0605650070032020e06050d007001403020e060576700140f0302510e0670019020e120605007009c03020e06050070f9b035d020e05008001428030e06052c700030a02053f1b007
  | 7, 1, 2 => 0x1432030e06052c70054032b020e060070003020e0605a0007000b3d03020e06007000b020e06050d007001432032b020e067000f0367020e05007000f0206503f0d0070003020e0605769f7006e020e06051b6f70019020e460605007000f3d03023406007001804020e0605007000b030206053f007005a020e060565007003d030a020e1b007
  | 7, 1, 3 => 0x140f0302640e0570003020e0605a200700690f0302063f0070032030a020e05007000f03022e3106007000f181f20060500700280302510e06007000f030285053f0070054030e06052c0070028190206053f00700633203020e06007000f020e5c060d007000f1e03020e060070003021206056500700a103020e060500700140f032d0a020e7
  | 7, 1, 4 => 0xa703021206050070003160e06056500700690f020e060d007000f03790e060500700140f03020e0650700030aa60e051b00700a5030206053f00700283d19020e06007000f030a3a053f007002803020e0605767000f3d0302010e007000f03020e068a007000803020e060500700140f03020e05307000f03020ea406007000f0302063f00a37
  | 7, 1, 5 => 0xab03020e06050070028021206050d00700030206503f1b00700140f2b020e060d700032b020e0665007000f3daa020e0600700140f0306053f2c7000f19021206050070028032d0a020e007000f030aa90e05007000f3d030a3a0e007000403020e06050070003020e06051000700140f032b02063f7000f03020e06a8007000f0a3a0e050d007
  | 7, 1, 6 => 0x28031606053f00700040320020605007002803020e0530007002a4803020e0600700280302640e0500700140f03070e0605700000f0302220e00600140f3d030e062c70069140f030e062c7000f030e0605ac00700000f1f07060500600140f0e06052c0d700283d0302120600700030e06052c65007002841020e0605007000f0302800605007
  | 7, 1, 7 => 0x3020e85051b00700283d03160e0600700ae020e06050d0070028032b02063f007000f03020605ad8670092600206053f0070028160e06050d00700690f030a020e0070f1803020e0600178001462030246060570003790e060565007000f19160e0605007002803020e06500070003020e5c061b00700140f18030a0e0570028190a020e05007
  | 7, 1, 8 => 0x30280060565007001c0b03020e0600700030206053f7600700030a3a0e051b007000f190e06052c00700282b020e060d007000f030e062c003b7006903020e061b007000302b10605b000700280306053f2c00700280342020e05007000f03020e068400700af030a020e05007000f192b020e0600700ae3d03020e0600700140f2a03020e067
  | 7, 1, 9 => 0x3d03020e0676007002818030a0e050070014032b020e061b70003020e0605b5007002803070e060500700020e06050d7600700283d030e062c007000f18600a0e05007000f020e0605b46f7000f03020e06b300700b23503020e0600700280e06052c0d00700031902120605007000f3d030209060070028030a021205007001403020e0605657
  | 7, 1, 10 => 0xfba030a0e05007000f030aa60e0500700140f1f024c06057000f0390660e06007000319160e0605007000f032d0a023f007000f030206563f00700b93d03020e06007004a3d03020e060070014030e06052c1b7000f030a0e05b8007000f020e06058c0070028b7020e06050070003b60e06051b007000f030e06058b007001f04024c0605007
  | 7, 1, 11 => 0x14283d03020e06700281a03020e060070060020e0605bd007000f0302053f30007001428020e06050d70003020e0605bc007000f1f03023106007000f58030e062c00700000f030215060060003020e0605bb00700140f19020e06057000f2d0a020e0d0070092600a020e05007001428030206053f70003020e06846500700282a03020e06007
  | 7, 1, 12 => 0x30a020e0576007002303020e060500700280302be0605007
  | 8, 0, 0 => 0x3020e4606051b0080014280f03020e06058000f1f030a020e050080000690f03020e06007000f03602b020e06008000f03020e0605b400800000f03020e850500700b20f3d03020e0600800002819020e0605007000f020e06050dc1008000f03027e0e060500800c00f030a020e0500800000f03020e5c0600700bf03020e06051b008000f03020e06057600800000b03020e0605007
  | 8, 0, 1 => 0x920f030206053f0080000140f030e06052c7000f03020e0605c200800002803021206050070000140f032b020e067000f0320022e0605008001f03020e06051b008000f3d03020e0600868000f3d3503020e06008000f3d03020e3106008000f020e06050d00868000f03600e06052c008000f18033a0e060500800140f03020e06053f800000f030a3a0e05007000f03020e060596008
  | 8, 0, 2 => 0x140f03020ec40605800620f030246060500800140f03c3020e06058000028032b020e06007000f030e06052c006f8000f181f020e060500800009260020e0605007000f032b020e06006f80000ae03020e060500700920f3d03020e0600800140f0360020e06058002803020e06053f00800002803160e060500700540f03020e060500800920f020e06050d00800140f3203020e06058
  | 8, 0, 3 => 0x620f032b020e0600800140f3d03020e0600800c50f03020e0605008000f3d03020e066c00800140f033a020e0605800140f020e06050d008000f2a1803020e06008000003020e060576007000f703d03020e0600800000f0302510e060070003020e06051b7b00800140f030206053f008000f03020e060540008000f03020e0605ad008000028030e06052c0070003020e06051b00868
  | 8, 0, 4 => 0xf030e06052c1b00800000f032d0a020e007009203020e06051b008000f030e06052c0d00800000f0302570605007000f032b020e061b008000f03020e0605bd00800000f03020e065600700620f030e06052c008000f0302c60e0605008000f032b020e060d008006a2803020e0605008000f0387020e060500800280360020e060500800920f030a020e05008000f03020e060565008
  | 8, 0, 5 => 0x280f3d03020e06008000f020e06053f0d008000f6e032b020e0600800280f020e06050d008000f1f03022e060500800000f03020e065000700140f030a020e050080028033a020e060500800000f03020e053000700000f0302640e0500700280f030206053f008000f1803200e060500800a70f03020e060500800c80f03020e06050080000142803020e06057000f020e06050dc7008
  | 8, 0, 6 => 0xf03020eca060500800000f2b020e060d00700140f03020e06051b800000f0306053f2c007000f03c90a020e050080000143203020e06057000f0366020e060500800140f03020e06050d8000f032b022e0e06008000f6e030e06052c008001403020e06051b008000f3d03020e063f008000f03020e0605c100800000f032b02063f007000f1f03200206050080014620f03020e06058
  | 8, 0, 7 => 0x280f030a020e050080000620302460605007000f030e06052c004e8000f03600206053f00800000f18030a0e05007000f030206053f00cb8000f032b020e06004e800000f03070e060500700000f3d030e062c007000f03020e06059e0080003020e06051b009f800000f0e06052c0d007000f6103020e060500800000f03020e06005b700005403020e0605007000f032e0e06052c008
  | 8, 0, 8 => 0x140f3d03020e067000f033a0206053f008000069140f03020e0670000140f020e06050d700140f0320020e06058000f2a032b020e06008000003020e0605650070003020e06053f1b00800140f03022e0e06058002803020e06051b0080000140f030206053f7002803020e06050d00800000f2a03020e0600700140f6e03020e06058000f030206053fcc00800622803020e0605008
  | 8, 0, 9 => 0x2803022e0e060500800000f03020e06003b7000f0403020e060500800140f03020e4c06058000028030206053f00700286e03020e060500800000f1f024c0605007000f03600a020e05008000f030206053f006f8000f03a9020e0605008000f3d033a020e060080000030e06052c1b007000f3a020e06050d0080000032b020e061b0070003a6020e06051b008000f03020e770605008
  | 8, 0, 10 => 0xf030206053f0d008000f1f032b020e06008000f020e06050d00d0800cf0f03020e060500800620f030206053f00800001403020e06051b700ce0f03020e060500800140f1803020e060580000283d03020e060070000140f030a020e057000028020e06050d00700280320020e0605008000f1f0302460605008000f03020e0605cd008000360020e06051b00800000f19020e0605007
  | 8, 0, 11 => 0x302b10e06051b008000f1860020e0605008000f020e06050d1b00800000f5803020e06007000f030a020e05006f8000fd103020e060500800620f3d03020e0600800033a020e06051b008002803020e4c0605008000f1f030e06052c008000f030206053f1b0080014bf0f03020e0605800620f020e06050d00800000f03021206050070003020e06051bb000800280f03020e06054e8
  | 8, 0, 12 => 0xbf2803020e06050080f6e03022e0e0605009007c03020e06051b008000fba03020e0605008000f6e030206053f008000f03a6020e0605008000f03d2020e060500800000f03022e060586700140f03020e460605800000f03020e3106007001f0403020e0605008000f03020e0605b80080003020e06051b006f800281803020e0605008000028030a020e05007000f3d03020e061b008
  | 8, 0, 13 => 0xf20020e06050d008000f3d03022e0e06008006203020e06051b008002803020e120605008000f030a020e051b008000f022e0e06050d00800000f3d0302063f007000f3203020e0605008000f3d6e03020e06008000f030a020e050d00800000f0206053f0d007000f6e020e06050d008000fd303020e060500800620f030a020e05008000f03022e06053f00800140f1f03020e06058
  | 8, 0, 14 => 0xf03020e88060500800d50f032b020e06008000f020e06050d004e8000f030206053fc2008000f0b03020e060500800180b03020e0605008002803020e46060500800000403020e0605007000f03d42b020e06008006a0f03020e060500800000f03020e066d00700000f3d020e060d007000f3d0320020e06008000f030206053f004e80003020e06050d1b008002803020e060565008
  | 8, 0, 15 => 0xf1803022e0e060500900280f19020e0605008000f030a022e0e05008000f18030206053f008000f035d0a020e0500800000f030a02053f007000fd703020e0605008000f6e030a020e0500800920f030e06052c00800a72803020e060500800c82803020e06050080003020e0605761b00800281f03020e060500800920f032b020e06008000f03d6020e0605008000f3d03020e06004e8
  | 8, 1, 0 => 0x20e06050d1b007000320020e06051b008000f2a3d03020e060080003022e0e06051b008000f973d03020e06008000f183d03020e06008000f0302b10e060500800000f3d030a020e0070000030206053f1b00700000f03660e0605007000f18020e06050d00800000f03020e066c00700000f0a020e050d007000f9b030a020e05008006e03020e06051b00800002803020e06054e7
  | 8, 1, 1 => 0xf186e020e0605008000f0302570e060500800bf0f3d03020e06008000f7c03020e06050080003020e06051b004e8000f8903020e06050080014920f03020e0605800280f030212060500800bf0f020e06050d00800140f030e06052c00800003d03020e061b007000f030a020e05004e800140f032b020e0600800000f6e020e06056f7000360020e46060500800bf0f030206053f008
  | 8, 1, 2 => 0x922803020e060500800280f032b020e0600800920f60020e0605008000f3d03020e4606008001803020e06051b0080000030a020e051b007000f1f030206053f008000f7103020e0605008000f020e4606050d00800003203020e0605007000f3d03020e06003b800ae0f03020e060500800d80f03020e060500800280f03160e060500800280319020e06050080003020e4c06051b008
  | 8, 1, 3 => 0xf030206503f00700280f030e06052c008000f1f3d03020e06008000f1f020e06050d008000faa03020e0605008
  | 9, 0, 0 => 0x920f03020e06050080f03020e0605008680f1f03020e06050080f03020e460605008bf0f03020e06050080003020e06051b0070f1803020e0605008000f030a020e050070f03020e4c06050080f03020e0605004e8000f3d03020e06007000f020e06050d0070f0320020e06050080f03022e0e0605008000f030206053f0070f6e03020e0605008
  | 9, 0, 1 => 0xf03020e06051b0080f03020e06050d008620f03020e0605008002803020e06050070f03020e0605006f80f033a020e060500800140f03020e060570f0360020e0605008000f030e06052c007000f032b020e060070f03020e06053f008280f03020e0605008140f03020e0605008
  | 10, 0, 0 => 0xf03020e0605007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 76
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
  | 0, 0 => 0x3ffc0007fffff81ffe000000003f03f07f8787879e19b0f01e3c38e38e6666666659956f00003fc003ff8000000000000000003fc0000007ffffffe000000000003ffc0007fff8001ffe000000003f03fe7fff87ff9f99ffffffc00000000000000000000
  | 0, 1 => 0xffe003ffffffff800000000000f01e0000003ff87f807f81fe1cfffffc03ffffff80000001ffff000000000038e0660066019814000003ffffc00000000000000000000003ffff07fffff879fffb000000000038e07f807f81fe14f01e03fc003ff8000000000000
  | 0, 2 => 0xf01e00000000000000000000000000003ffc00000000000000000000000003ff87f807f81fe1c000003ffffffffffffffffffffffffffffffc007807f807e01e3f01e0000003ff8000000000000fffffc03fffffffffffffffffffffffc00003fffffffffffffff
  | 0, 3 => 0xf01e03fc003ff87ffffffffe1c0f01e3ff8e38e60000000000000f01e3c3fff8e60000000000000f01e3fffff8e6666666659956001ffc000000007fffffffffff0f01e3ff8e38e6666666659956000003fc000000000000000000000003ffffc0007fffffffffe0
  | 0, 4 => 0x3ff8660066019814f001fc00003ff8007f807e01e30f01e003ffc0007fff8001ffe000000003ffc0007fff80000000000003ffffc00000000000000000000003f03fe7fff87e79ff9f00000003ffffff80000001fffff01e0003fffff87fffff81fffc
  | 0, 5 => 0xffe003ffffc000000000000000fffffc00003ff87f807f81fe1c0f01e3c3ffffe7fffffe7dfffffffffffc003fff80007ffe001f0f01e3c3fff8e67fffe665fff60f01e3fffff8e67ffffffffff6ffffffffffc000000000000000ffffffffffffff800000000000
  | 0, 6 => 0x1ffffc00000000000001ffff0f01e0000000000000000000000f0003ff8e38e6000000000000f0000000003ff87f807f819814f01e0000003ff87f807f800000000003ffffffff800000000000000000000038e07f807f819814fffffffc0000f8000007860004
  | 0, 7 => 0xfe1ffffffc007807f807e01e3000000000000007f807f81fe000f01e3ff8e38e67fffffff995600000003f03ffffff87ff9ff9f0f01e000000000000000000000fffffc03ffc0007fff8001ffe00f01e0000000000000000000000fe1fc03ffc007ff807f8001e3
  | 0, 8 => 0xf0003ff8e38e67f807f819814f0000000003ff8000000000000f01e03ffffc007807f807e01e30f01e3fffff8e60000000000000f01e003ffc0007fff8001ffe000000003ffff07800000000000000003fc0000007f807f8000000fe1fc03ffc0078000000001e3
  | 0, 9 => 0xffffffffffffff800000000000ffe00000000000000000000000f0fe1c00000719800000000009000000000000007f807f8000000fe1ffffffc007ffffffffffffff0003ff8e3ffe000000000000ffe000000000007fffffffffff0f0003fffff8e6000000000000
  | 0, 10 => 0xf01e0000003ff87f807f81fe1c0f01e3c38e38e666666665995600000003f03f07ffffffffe19bffe003ffffffff80000000000000000003f03f07ffffffffffff0f01ffc38e38e6667fe67f99f70f01e3c38e38e67fe67fe599560fe1fffffff8e7e67fe67f99f7
  | 0, 11 => 0xfe1ffffffc0078000000000000f01e003fff8e600000001fff6f01e0003fffffffffffff9ffff000000000038e07f806601fe140f01e000000000000000000000000003fc0000007fffffffffff0f01e3fc0000007ffffffe00000f01e3ff8e38e6666666659956
  | 0, 12 => 0x3ffff07fffff879fffb00000003ffc0007fff8001ffe0000000000000007fffffffffff00000003f03f07fff87ff9e19b0f01e3ffffffffe66666659956fffe03ffffffffff807f81fe1cf00003fc003ff87ffffffe0000000003fc000000000000000000
  | 0, 13 => 0xfffffffc0000007ffffffe0000f0fe1c3c0007198000199a0009f0fe1c0071c7198000000066a9f0fe1c3c000018000001820000fffffffffffffffffffffe00000f01e3ffffffffffffffffffff0f01e3ff8e38e6667fe67f9956
  | 0, 14 => 0xfffffc000000007f807f800000fffffc000000007fffffffffff00000003f03ffffff87ff9ff9ff0fe1c03ffc719ffff8001ffe90001fc000000007fffffffffff001ffc000000007fffffffffffffffffffffc0007fffffffffe0ff1fe3ff8e3ffe7fffffffff5e
  | 0, 15 => 0xf00003fffffff8000000000000ffe00003ffc0000000000000000f01e3ffffffe7ffffffffffff001ffffc0000007fffffffffff000000000000007ffffffe00000f01e3ff8e3fffe6667fff995f00000003ffc0007fffffffffff00000003fffffff8787879ffff
  | 1, 0 => 0xfffffffc000000000000000000f01e000000000000000000000000000003f03f07f8787879e19b0f01e3c38e38e67fffffffffff0f01e3ff8e38e67fffffff99560fe1ffc38e38e66666666599560fe1ffc3fff8e7e666666599f7f01e0000003ff87fffffffffff
  | 1, 1 => 0xf01e3c3ffffffe6666665ffff00000003ffc0007f800001fe00f0000003ffffff800000000000fffffc03ffffff800000000000fffffffc003fff8000000000000fe1e3fffff8e7e66666659956f01e03fc003ff87f807f81fe1cfffffc00003ff8000000000000
  | 1, 2 => 0xffffffff8e38e67fffffff99560001fc00000000007f807e01e30f01e3c38e3ffe7fe67fe5ff5ef01e0000003ff87ffffffffe1c0f01e3fffff8e67fffe665fff6ffe003fffffffffffffffe0000ffffffffffffff80000000001f0f01e3c3fff8e67fffe665fff6
  | 1, 3 => 0x1ffc00000000000000000000fffffc00003fff80000000001f000003fc0038e07ffffffffe14ffe003fc003ff8000000000000000003ffffff07fffffffffffb0f01e3c38e38e67fffffff99560fe1ffffffc007807f807e01e30f01e0038e00007fff80019940
  | 1, 4 => 0xffffffffffffffff807f81fe1c001ffc03ffc0007fffffffffffffe1ffffffffff8000000000000f01e0000038e07f807f8198140fe1fc000000000000000000000ffffc03ffc007fffffffffffffffffffc003ff8000000000000000000000000007fffffffffe0
  | 1, 5 => 0x3ffffff07800000000000fffe03ffffffff800000000000000003ffffc007807f807e01e3fffffffc003fff80007ffe001fffe1ffffffffff8000000001e3f01e03fc0000007ffffffe0000ffe00003ffc0007fff8001ffe0f0fe1c0071c7199999999a66a9
  | 1, 6 => 0x3fc0000007fff8000000000000003ffc0007fffffffffe0f01ffc000000007fffffffffff00000003ffffff80000001ffff0f01e3fffff8e7e67fe67f99f7ffe1e3ffffffffffffffff9956f01ffc00003ff87fffffffffff001e00000000007f807f81fe1c
  | 1, 7 => 0xffe003ffffffffffff8001ffe0f01e0000003ff87f800001fe00001ffc0000000000000001ffff001e00000000007ffffffffe1c001ffc000000007fffffffffff000003ffffc0007fff8001ffe0ffe1e3ffffffff800000000000000003fc003fff80007ffe001f
  | 1, 8 => 0xf01e0000003ff800000001fe1cfffe0000003ff87f807f81fe1cfffe03ffffffffffffff81fffc00000000003ff87f807f81fe1c000003fc0000007ffffffe00000fe003ffffc007800000000000ffe00003ffffff800000000000ffe003fffffffffffff879fffb
  | 1, 9 => 0xffe003ffffffffff807f800000ffe003ffffffffffffffffffe0001ffc0000000000007ffe001f000003fc000000007f807e00000fe1fc00000000000000000000ffe00000003ff8000000000000fffffc03ffff07fffff879fffbffffffffffffffffff8001ffe0
  | 1, 10 => 0xffe003fc0000007ffffffe0000fffffc03fffff87fffff81fffcffe1e3ffffffffffffe665fff6ffffffc3fff8e67fffe665fff6fffffffc003ff87ffffffffe1cffe003fc000000000000000000f01e03fffffff87ffffffffffcfffffc00000000000000000000
  | 1, 11 => 0xfffe03fffffffffffffffffe1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc458899bffdb787fffff81ffe021242447f03f07f8787879e19b1f03e3c38e38e6666666659956fa8003fdb6fffaaaaaaaa8aa00889113fd249252fffffffe000044488913ffc9287fff8001ffe0b33664cff23ff7fff87ff9f99ffffffe224924855555555755ff
  | 0, 1 => 0xffe003ffffffffaaaaaaa8aa00f21e4088927ff87f807f81fe1c776eec02db6dad00000001ffffd2024088927bf86e806e81ba14ccc003ffffdb7aaaaaaaa8aa00656cad57ffff2ffffff879fffbd21a4088927bf87f807f81fe14fa9f53fdb6fffafffffffffe1c
  | 0, 2 => 0xdfdbfa224920845555555755f644488913ffc9287fff8001ffe012024088927bf86e806e81ba14000001ddb6db7aaaaaaaa8aa00edfdbf776d8407917f917e45ebf21e4088927ff87f807f81fe1c776eec02db6dad00000001ffff333ffc000024855555555755ff
  | 0, 3 => 0xfa9f53fdb6fffafffffffffe1c9f93f3ffaebaf6ffffffff99565f4bebd3fff9ee7fffe665fff6dfc3e3fffffbfeeeeeeeedbb56001ffc000000005555555755ff9f93f3ffaebaf6ffffffff9956889113fd249252fffffffe0000ccd99bffffdb7affffffffffe0
  | 0, 4 => 0x12024088927bf86e806e81ba14f201bc88927ff82ad52ad6abe37f6fef13ffedad7fffd455ffff44488913ffc9287fff8001ffe0ccd99bffffdb7affffffffffe0732e64c7f27feffff87e79ff9f8891122092492855555556aa00f65ec99bfffff87fffff81fffc
  | 0, 5 => 0xffe003ffffffffaaaaaaa8aa00fffffeaadb7ffd7fd57fd7ffff7f6fefd7ffffeffffffe7dffffbbb776ec0036d780007ffe001f5f4bebd3fff9ee7fffe665fff6dfdbfbfffffbfefffffffffff6ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 0, 6 => 0x888eeffd249252aaaaaaa955fffffffe224924855555555755ff9f8003ffaebaf6aaaaaaa88800f2124088927ff87f807f81ba14f21e4088927ff87f807f81fe1c000001ddb6db7aaaaaaaa8aa0092124088823af07f807f8198149a9352a80000d0000007860004
  | 0, 7 => 0xde1bf776d8007807f807e01e3ccd99aaadb5b787fd57fd7ffe09f93f3ffaebaf6ffffffff9956332664cff27ffffef87ef9fb9f9f93f222082084555555571156ffffff33ffedad7fffd557ffff7f6fee024924855555545555ff8570ac8a4912557f807f8001e3
  | 0, 8 => 0x9f9243ffaebaf6ffaaffa99814f2000088927ff82a802a80aa00f21e415524a482d52ad529541cdfdbfbfffffbfefffffffffff6dfdbfb33ffe9ac7fffd557fff6656cad57ffff2ffffff879fffb889113fd249252fffffffe00000560ac024900050000000001e3
  | 0, 9 => 0xffeeefffffffffaaaaaaa9ffffffe0022249248500000000000020240400000401000000000009801000880012507f807f8000000de1bf776d8007807f807e01e3ff8003ffbefffeaaaaaaa8aa00ffe00222492485000000000000dfc003fffffbfeaaaaaaa8aa00
  | 0, 10 => 0xfa9f52a8927ff87fd57fd7fe1c9f93f3e38e38e677777777995621353447f03f07fd7d7d7fe19bfff113fffffffffffffffeaa0021242447f03f07f8787879e19b1f03ffc38e38e66677667799f79f13e3cb8e3af67fe67fe599561fe3fff7efb8e7e67fe67f99f7
  | 0, 11 => 0xde1bf776d8007807f807e01e3574ae802db69ac00000001fff6f77eeddffffffffffffff9ffff520a40809279e87f806601fe145f4bea024920845555444555f6889113fd249252fffffffe0000dfdbfbff6db2d6ffffffff55f69f83e3ffaebaf6eeeeeeed9956
  | 0, 12 => 0xedfdbf77ffff2ffffffd7ffffbccd99b33ffc9287fffd557ffe000000000000000000000000000a13424cff03f57fff87ff9e19b1f03e3dfbefbfeeeeeeeedbb56fffe43ffffffffffaaffa9fe1cfa9113fdb6fffafffffffeaa00888003fd249252aaaaaaa80000
  | 0, 13 => 0x88911220000000555555560000ffffffff6db6d7ffffffff55ffa0b4142c0006118000199a0009606c0c005145090000000066a980901028000010000001820000ffffffffffffffffffffffffff1f03e3dfbefbfeeeeeeeedbb561f83f3f7aeb8e6e67fe67f9956
  | 0, 14 => 0xfffffeaa4936d57fd57fd755fffffffe224924855555555755ff212424cff27f7ffaf87af9eb9b646c8d13ffcd297fff8001ffe90001bc000000000055005601e3000eec000000000000000155ffffffffffffffffffffffffffffff9ff3ffbefffeffffffffff5e
  | 0, 15 => 0xfec003fffffffaaaaaaaa8aa00ffe00333ffedad2aaa8000aa00ffffffffffffffffffffffffff889ffffd249252ffffffff55ff001110000000005555555600001f03e3cf8e3af6e6666eed995644488913ffc9287fff8001ffe021242447f27f2ff8787879eb9b
  | 1, 0 => 0xffffffff6db6d7ffffffff55fff21e400000248055005501541ca9b53667f03f07fd7d7d7fe19b1f03e3c38e38e66666666599561f03e3dfaebaf6eeeeeeed99561fe3ffe3cf38e76677667799f71f63efc3cf38e76666666599f7f21e4088927ff87f807f81fe1c
  | 1, 1 => 0x1f03e3c39e79ee66666665bb5644488913ffc9287fff8001ffe0f76001dfffffffaaaaaaa8aa00776eec02db6dad00000001ffffbbb776ec0036d780007ffe001f1fe3e3f7efb8e7e66ee66d9956fa9e43fdb6fffaffaaffa9fe1cfffffeaadb7ffd7fd57fd7ffff
  | 1, 2 => 0xffffffffefbef7ffffffffddff0001bc000000000055005601e31f03e3cb9e7bfe6ee66ee5bb56f21f5088927ff87fd57fd7fe1cdfcbebfffffbfeffffeeedfff6fff113fffffffffffffffeaa00ffe667ffffffffaaaaaaa8aa1fdfdbfbf3fff9ee7ffff777fff6
  | 1, 3 => 0x1ffc000000005555555755ff3326640000248500000000001fda9b53fdb6fbfafffffffffe14ffe003ffffffffaaaaaaa8aa00edfdbfffffff7ffffffffffffb1f13f3c38e38e67777777799560560ad576d8007802a802801e39f93f333aea8a47fffd5579956
  | 1, 4 => 0xffffffffffffffffffffffffff445ffd13ffc9287fffd557ffffffe1bfffffffffaaffaafeabe39f93f2aa8a3af47fd57fd799561fe3fe224920854455445711f7057ffc024900055555555755ffffffffffffffffffffffffffff001998000000005555555755e0
  | 1, 5 => 0xede003ffffff7faaaaaaa8aa00fffe43ffffffffffaaffa9fe1c00000155248002802a80280000332664cc0036d780002aa8001fffe0afffffffffaaaaaaa8abe3fa9f53fd24b6d2ffffffff541cffe88b33ffedad7fff8001ffe0607c1c005145091111111266a9
  | 1, 6 => 0x889113fd249252fffffffe000044599913ffc9287fffd557ffe0f21ffc000024805555555755ff0000000092492800000000aa001f03e3d7aeb8e6e66ee66d9956fff3f3ffffffffffffffffbb56f21ffc88927ff87fd57fd7ffff001e400000000055005501541c
  | 1, 7 => 0xffe88bffffffffffffaaa9ffe0f21e4088927ff87f807f81fe1c000eec000000000000000155ff001f500000000055555557541c889ffe200000005555555755ffccc88bffffdb7affffaaa9ffe0fff3f3ffffffffffffffffbb56000000cc00125280002aa80000
  | 1, 8 => 0x720e4000926da800000001fe1cfffe42aadb7ffd7f807f81fe1cfffecbffffffffffffffa9fffc00000088925b782a802a80aa00000001dd249252aaaaaaa800000de003776d8007802a8028000077600002db6dad00000000aa00ffecaffffffffffffffaf9fffb
  | 1, 9 => 0xfff003ffffffffffaaffa8aa00fff99bffffffffffffffffffe00017740000000000005556001f08811375248002807f807e00000de1be224900050055005601e3ffe002aadb7ffd2a802a80aa00ffffff77ffffaffffffd7fffffffffffffffffffffffffffffff
  | 1, 10 => 0xfff113ff6db6d7fffffffe0000ffffffbbfffffd7fffffd7ffffffebebffffffffffffeeedfff6fffffff3fffdef7ffff777ffffffffffffffffffffffffffffffffe003ff6db6d7aaaaaaa80000fedfdbfffffffafffffffffffc776eec024924850000000155ff
  | 1, 11 => 0xffff53fffffffffffffffffe1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 217 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 217 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 217 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 217 then wireAt i else 0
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
  | 5 => 1
  | 6 => 84
  | 7 => 817
  | 8 => 698
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8c9adb03
  | 6, 0 => 0xcf963701cf63b683cbb707a0cb684a2bc79ccf44be5f94b8b738b22cb71bc63db1acd169b19bac48a99d90e5a8e43f8ba898f95fa7ac612ca47708eca2cc6d9d988bcd588f91ed7988ae79e585bc3ca8836cb9f7814e55687fdd23b07d65bb2a7c37a3417bff4cd57a712e6278e344a87886742b7801b4cf77eab19a77612cc272d22d64723b0da86f1a97b86ab4e91d693d32d061e3f17d5e8d350f5e3f6a995937713b5422008551576c924c8d0bf74c1e56634c0631954c01a8be483f270243ff84ad41d77556403503d93ed069183c2f4c70386e1c9a259702481f1b714e1ed394f91b4d4876153e9015111f62da0c946dd4070e93050669dfa303fa3618
  | 6, 1 => 0xfdbe6ba5f9d8ca88f89bb017f897270df8876c37f381eee2f26e8c91ec2752a7ec02cc46ebee6eabea0d1066e564a16ce0faa10cdca9d8bad9ce0a43d7b7b164d58d4c87d4f6b8f2d4ada2c5d1b92872
  | 7, 0 => 0x1101aadf10a1038e0f9bb3750f5ad0bb0f050e7a0e4ce0bf0e0131d90dcbf8620dac57240d9438bf0d9376f60d69f8b30cdbdeab0cd661dd0cb37f490c902a490c83aacc0c51f0e90c18f2de0babf4c40ba052fb0aec1de60a35e04f09fc4ace09e6b04b0915a7cb08ff05a50891d3ec088b7ed4087b508f086e1a3a0853a23f079c6dbe07986884076ca8b5067b72fa063f18960605112305f4b6be05d2bf3e0538722e04c274a2043d1c7b0439375003d71d2a039d8bc80397bbd803864bf002e13e8302d6b59702c0323a02b2fbe502af43b602a8b1740285c8da01d9bbc601b2b473012c01f600e3454100957acb008f066d005a07ef002734cd002483ea
  | 7, 1 => 0x2116864820ae5540208cfc25205b4efb201a0e202014f6c61fe61bc21f545e271f435fe11e40eba91e2d3a7e1dd1b9f71d8b96251ce915e71cd8a5b11caf01861c99364c1c71e4881c3db6211c1b4f211bff9afc1bc4a233195b1c341931313f190d62d619011df91885cd541874ded0181c0ca31815c0da179f56e01700d23a166030cc163e723d160ad2b8157da31b157ca56d152fb4ee1515ef1014a2713214675938143cdd4213f3707213cdcef51381e6ae137d159a13525e14133996d8132f3bae12e3be4f12542bc4124b489e12488312122e4189120d0f3e11ef46d711949130118e29a21170a8141164664f1145b3e51145afce11333a9711279cb4
  | 7, 2 => 0x345eaefb33c7430733a2557d33a1d4ea32af8f59328d461d32607e9c3230c0b73229cf8a31932a86317ba9593164e7e8312906ef30fc9c9530c1874830be633530a5d30e2f3605002f2b26282ea390a62ea2529b2e92a2222e8bd2fe2e51cea52e2d98992dd66be52dc2b55f2d457aa52d23749a2d121e5d2ce16d0d2c76e7bc2c2916912bdfc8002bd80c312b7c21eb2b0f830c29b903242931c02929076536290181a128f587ba28e7344628c575b728727a44283e128927daf619274f2814274327e3272ca486265d765726041914260300c025fe02b425c10396254b371e2490f63623409b35231151c222cbbd57222cbc9921c1e7cd219409bf21811b9d
  | 7, 3 => 0x50163bdf4ff47d504fdeef984f9125224ee0995c4ecbfa234ec417a04e50438c4e04f6154d3320ad4cdeec904c940c4e4c350c634bf6ce9c4b94d3bc4b4b224f4b38e61c4afcafb34ae764b14ad4bf8d4a8dc97d4a386e6c4a2d75e249dd75b747e966d44763d512474270e246007c0b459003fa453692d3435eeaeb42d14849429614b6426a40324238d4a841c1df4a412ec884412d465e3fb0da903f9cedd33f61959f3f0ca2f23ed82e5f3ea2494b3d6d90453d57ec1e3cf23fa03c766e513c5ebc873bb7bdcc3b9a69de3b8dcaae3b059d2939f2e42d398eef70395d73d238fe7c863845b196377f50a636e9b4de36823e553652973f3632ba1835d2ac59
  | 7, 4 => 0x64e1daf264d6d43f64d481e5642f99e063e0daa3630a18df62fb681962d9b3b162d1bbfe62ccf2c461facfcd610db66060a491855fc444005f97c6c95f8e52905f543a115f4173ee5f310cdd5ef892cd5edb5d4e5ec9c80b5ec9502f5e0501665ddd122b5d89450c5d83b32d5d557ca95d448e255c8581a55c6f06355c19f3645b3fd6e45b3480da5b0271485ae63bb05a8cb3435a3f1ea559a4ebb6596a12495913636a58880384582def595821f3d657b36da457896fd05760a78356b3e7e056650c995627727b55d15a345547e0d5552e0ff854ab2a7e5402e19b53fe502253be1ef9536a91e25339be94528bd74f522f72ed51f84f4f50ffbcde50447e7d
  | 7, 5 => 0x770b5dba7703b2f776faa74276e12fb8767a75a57664c19b7569796b7567283f755d61e374f0820b7422c4b8741abbac73a2ad4573405c5672e1d64372562a0c723a674d72397c5b72226be5718e10147165625d71258e1070abd6ca708c04e070509656703e3a6a6fdf32616fa21fcf6f6568216f5f618a6ef370ce6ebd3d3c6e295eb96de78ef06d8974c26d7d4e1a6cf638bd6cd6c8606c659a6c6c5f0b096c51769d6bc734426b7f01cc6a42d5ae6a32bad16a24140c69fc764669a3cd4068e6710468d49d9f688b2a536889e073684f5148683839c56833b0ee679e92206788b51967435ca3673ef015672a9d2f665459e06602c52a6501cb2c64e4a61b
  | 7, 6 => 0x89e85fd289c0709789af62c189a8159289943981897363778959ec9e88de689b8775b44a87629a468739ef8786e6f14d86c99a1c86a9c832868ac88b865bfdbc864f6fe9864a176185ab3a86855f55c784b2bac684948c638422344c840552428395fa12830fccba82c48793827cce5b82649a208255a15a81c1eef58154045e8141899c80c9e8bc80b0623380a908897f16c98d7e8f65687e36f1407ded75287d31c4957d270a877ccf0fb37cc9d9287caee35a7c8e66227c7c0eb27c0960437c06d0a07bf5e21c7be512117b2246947b205a2c7abf3d3f7a7172c97a5cce30798cf91f7923b56e78bfda437897571878276393776d562d77285f47770df731
  | 7, 7 => 0x9f0c4dd99ef1b5419ee8402f9e57715f9d805d989d693aad9d1992669cd608989cc9803f9c9786ed9c6f634c9c6c15489c0c149f9b86401d9b6fb6219abf434899d39a8b998be164994f053598c5d583985f992398562f2d97bb0c79971b8fdd97199f7896908a20966ea3a3965f42d894b87c5b949fd3b9941cb9ca9393c6f5937bc7e492ce3a7a92cca6ac928f37499254013c91cd47c6919a97cf913fc5b2908c724c903084ac901e67d39004c8ca8f5a87fa8edd9d958eb51a6a8e9086588e51afca8e42fc948dfc33d78d6c3d408d391bff8d32f1478d1bab228d0962348c41e2628b9d7ae68b7b25358b4ea12b8b00c48f8abe55c88a6c67b38a5d4af8
  | 7, 8 => 0xb2b73e45b2b322e4b2451aecb240e58cb1ea7882b1dac734b12eba5eb10fec96b0de6a5ab0c05a58b0a34f87b0a24d24b01a02feb0040d53afc067caafa095e0af52cb6aaf39fd97aead3e3dae931819ae5f719fadd8cfcbac9d4b7eac2d1129ac19839babe09f9fab739c09ab6fb49cab4a57d0ab3fbadbab1e6490aafa63baaa9049f6a9be5ca7a9adeff5a8c8c70fa84df81ca82dbc4aa7df69cca7d15241a7beda6da76d6ab2a6f2a527a6b6a45ca696b787a60554f0a5efcd55a5df2d46a59c86faa454e127a3f8e0c1a350b499a2fe8bf2a2d4b0bba2c5ab50a269bdb0a20951b7a1ee44d8a16c647da02c1f6aa00744bda0033c269f73db939f620840
  | 7, 9 => 0xc9b90957c952a32ec90df1b9c8fcf0d2c8b0bf57c88d9223c7b1a5d8c76058dbc6de1daac639282cc621d0a5c5ff5d4ec56630fac4cb018fc4b2ba15c470b142c465a25dc4634583c3d27677c3aba13ac39e6ae5c30144a4c244f79fc18604b2c1609695c11c134cc10ff2eac0a9111cc03691f8bfe9d392be4a9776bdb112e4bd8f8998bd816734bd67066dbd343ab3bd339cbebb8b5491bb45ae94ba2d1138b9012b50b8bbdcffb89f86c5b89a4bd5b88c586ab7b5fe2fb7abe818b78e6097b777c4cfb745e89db73205ddb6fad843b6c626e1b69bac16b5f4d533b5ccdfd7b57b861fb55bb435b50de9bfb471f2e3b3d61c99b34acaf8b2e6f780b2df2d80
  | 7, 10 => 0xdc185a64dbe94ecddb8b9fa6db8828b0db83f44cdb57c61adb321b75db126aabdafe5c63dac79d07d9ec8cf9d9e22a7dd9dfe7e9d9c9648cd90dbaecd8de652fd8c02ba6d8b3a6c1d8726130d8196692d7c9d0fdd74b9fccd72db63cd723b091d62e3078d5c21fb2d58334a3d545c405d512fa53d45cea96d42cda16d411b917d40d082cd3cffe8dd3bf3db6d39c51fed31f1a50d202a09cd168923cd146d3add0463fbbd01e5080cfe97582cfe00e55cf7ca42eceb80f27cdded999cd811539cd7b9949cd5ae5fbcd3d5fe9cd277a05cc8bc1fbcc669e25cc63f5ddcc57ed5fcc478247cc32499bcb82671bcb575513cb214f4fca63322bca427d5fc9e68fbf
  | 7, 11 => 0xf0f52b22f0e810f0f0dfaaf5f0b3f493f00a504bef8effa6eecfa477ee9f484bee5ea42fee5c41c7ee3729e4ee0f2c2aedc1cf3dedc161b4edb7f0c9ecc37b31ec953893eb9112ffeb6ffff9eb5b6847eae39d92eab87239ea3b2c37e9d2a346e95de944e8b96856e88adf22e7ce666ee7911db5e6e25abfe6ac7296e668c321e664030de618b202e603d098e56d3d5be485ba91e42b15fce3995c9be35b233be31685e2e2d72b5fe2bad37ce2a9854de27f78bfe24d3f82e2134819e1875d54e17f25fde13f12a1e0f8803fe0dbc101dfbb6003df358e02df2f56a6dedfcd84de98d7abde4398c7de096a95dd3f792adcceff1bdcc11cffdc9f5b07dc8abbce
  | 7, 12 => 0xffdf9f6affa51c9eff7bac96ff7a5a54fe9888c1fe911225fdacc1effd9c6aa0fd1e2335fcca35e8fc792c06fc292bf2fb81bb5afb70e3a1fb48ea22fb3c12e1fb3c0fc5faf72a31fad5b815fa9c8f2cf905cab7f89d3c11f8604d8ef85763bff7ea53a7f7aedcd5f797e8f0f766e720f6be1b59f665e77af5ef30d3f5d7378cf5c63c0bf59009adf57ed808f4f61812f4e170d7f4d3bca8f48dc47df3e9b994f3e65ab9f3e0c51df37ced92f2ea46def256d183f25056e8f1ee5b8bf1a962f8f10f8f43
  | 8, 0 => 0x13741cbf13172ba712afea60127e0843121250461203cd3d12034bf411aa665d119d300811984aaf1134d98b10fb98ac100673930fbeca550f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50d82bce40d35e4690c773f860c6a0e1c0c5d09e50c0d30c80c00dc9d0bfe0a830ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6089092cb07db97c8074f5184072f7f9a072b44210709c49806f8520306e1b524069910f8068a022605dedabf0564034604d9263804c06354048b09aa0455b23903cba4fa03adfa42033360f9031a46c5030285c302b2e7c002364b0c0207384501dbcf08012c9525011ae94c00ddf2a3009a68d50028e6e600274461
  | 8, 1 => 0x2de250752dbd1a322d3767d92b7606152b6edaf12b61d0852adb030f2a709c1529cf964b29c14690299e18fb2991e011298a64c92946da27292cd5a028f77bf628e43b1e28d33cda27700177276d1af32629e4ba254a64ef25050bbd24b74147247c3e7f2406283b23d66c0123771c9922cbe4a5229502d82227758f21f21be521e27f22216a7a5e20d53b2f209f6777208bda8c2073dbac20413c611f6c42e51f598dcd1f233dd11ebe6d631e4504de1e0615001dedaf2f1d6cc1251d29cf891cf51ab41c726da01c4f9d401bfa5e071b5837d81ab270b819cec221191da05119056fde18d249fc179e92531795e897165c071914d8760713d5d6711398ef50
  | 8, 2 => 0x44e8ce4a44bce07c44a1f9124424224d43007ac44210a9cf41cdcf1041bedf38416d3a76416b83fa41579f7d40fbaa5140c24e17404f1c0b3ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383ef803273e95daab3d8dc4c93d4653de3d421e443cecc7523ceb48163c82caf53c1a0eb13bef7fd43b7a38d33a93fdb63a909cad39def1f938bf936637839df3375cae6736749073367039433665029135758c3a351f28e73517af453415ef49340a2dc333fa8a6f331bd8e23312de0632c3fab132a3cb59326d6092322fe9df321af59831cd2cc2316461b031579351307e3de22f6adf782efb36e42ee480802ecb0af82ecb07db2e8161812e5e87332e5ad0f4
  | 8, 3 => 0x5ccd19515c99a7b05c09abb45b642e405b03cc9f5ab1743c5a9e160e5a659f515a4f1bf45a41e59f5a3189ca5a079d6d5843cc1457fb0ff157b36da45709eed656f6dacc56bc14ea55b0691a5531749d54acda40547a381d53f686ff53af9a6d536d36bc52d9dbb352c743405288adbf5259d3f6520d432651e8ca485169f3c25146eedb4f67b15a4f47666b4f3dc68f4f23b3f54d654bd94d5b0f1f4d1f0d0a4c9babef4c82c5e34c705a914c3413564beff0934b8bd0864b3cec394b1a6c944a558d764982a83a48f2133348729a87485d335648262bfc47aa8650479eb2bf472d020f4729fcca4719203d462a81b7460f732745c4a49d455186bb4550b8f7
  | 8, 4 => 0x73e2a59b739aba4d737eae2a726882b6723112c2722f1a6071e3484c712eded371246430709007b37014b70e6ffb47d66ff842d26fe334a96fdeeb236ecdba586ebce14c6e9f6f316def1a866ddf9bf86ce1db266c7230226c6fb5386c3fb0cc6be59fe46bd100ab6ba28d866aad1ab569f4777369a020e96990f25068f2e2c1689a8b93687be4eb686b79bd67c38335670c27f966e9ba75668492776673a3f365cf86ba6589e6d0650d018564fe0ced641f140363e0daa362e4a82461ef8f4561cbcfb861c4ca0961aab76f615cecf9611f4c9560e2837260de9ed75ffebdc45faa0f485f42f66a5f0070025ec4e5225e76f40d5e43ef4e5d9313835d47c01c
  | 8, 5 => 0x8679d8ee863e8dca86327a60862c0e7885a5fba684cb225e84bd3283848e733984515c62841082cd83a7510f8366f5eb8338b34d8335bccb82912c5381a0fddb81609163814eb243813494a080f8674380bf2f2980761e00800163fe7fd0a08c7f3218677f19460a7e64327c7e439ce07e29b6107e1902957d8efbe07d4fed507cd1c3137c77bd5f7be224367b71e4607b34b1e67b2ac4d77b0410d47a915ed17a73dcc57a4a86af79fcbc3979eed83c79eac4a47922f37979026b76789c2ad678684b4e7824a817775fe21d7703944876f5200b769239d87656ba3b7610422375f5044775a33844757c98e9757993917433b9e77432ac4a74202eff73f2d574
  | 8, 6 => 0x9e7fde839e6b37349ddc40279d99e6009d4346a79d31aa1e9d1eedb49cc2dcc39c2db8489b2729919b2579739af4a6149abe4f1999f3538199e605dd99601a5b99563c299953801d98a02c33988a940b986b230f9856c76d980b978697c1956c973ed5bb971576b396c7ac3d95dafd7595a5e402954fdbb9948b205492ef866592b76c1d9292db56924c0e4492251e7691ffe788919acc22916cbbed90bff9e99089b001904481bd8f50254b8e8a72468e53f6198d6196138cf5db518cac0e998bf9ac1f8b313f378af104c38abc432d8a80765f8a59084f8a4c21108a31c0758a2c30a9891d8b7388f3d1a288d9bf08887fc317887d9a7e878f7c00869920c3
  | 8, 7 => 0xb91526ddb8fca74cb873dd03b6b87180b6ad522db5f3d32ab5c96880b4e46663b4ca53c9b3b7a952b36f1e86b359fd8cb1b9b89cb1969067b144ece3b0d1dbe9afe6373aafb0dd90af890e33af29480eaf18598aaec60e88ae748abfae42d19aae295ad8adb40031ada8e087ad512624acd12ef0ac905a35ac857047ac36fad4ac03c689ab8d39dcab8343f3aaab0016aa8f5ebaaa0ea173a9dcb0daa9873909a9167427a87d0737a854886da7b45779a7a52599a787170ba7325707a6c36e48a69ea38aa641cd3da570bcdca4c972f6a4219285a3bc95ada2bcd0bba2856c09a1f93924a1893cd7a1798e48a09fc5889f7083209f665d639ed6f20d9ea809f7
  | 8, 8 => 0xcf56029bcf2bfc21cee4c0d7cd8669b3cd75390ecd6a2309ccf611f9ccaea0ebcb9ed109cb56f0a8cb4a5d35cb1b126ccb0bf4d2caea6e3dcaada87dca6f605dca247a61c93813c2c92832a7c88e04d1c7b2b977c749d4ecc6961c3bc665ab70c5d12534c5abd254c57678aac550af1cc4724e40c401c7bcc3c94e1ec397ce49c30c1d85c2a33399c28895cfc25b793ec24ca125c2054b3fc1c961a3c1b2fdc6c1a17268c1905420c1162fb5c0b1d38bbffa6377beaa9bedbe9aca89be46a967be447e4cbd501a59bd29a123bcbc66dcbcb08eaabc61b383bc493651bbe65413bb73ec4ebb314856baf6b536bac7e909ba6412eaba193071b94a71c2b917cd8f
  | 8, 9 => 0xe90c618ae8518078e7b46f4be7919837e646e807e5b9d19ce5b3348ae567925ae548998ee4f1973be4c3df4fe48b24f7e2b31bb3e2699555e25122e0e1b418c1e079795be052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df80c0bcdf632782df3590d5dde4342cdd4e61d9dd2676c2dcdb46dbdcae7700dbc995a6dbadbba2dba22175db943bfcdb22e5a3da3e4308da3bba91d9ce1a0cd9997548d980a4dad94d664ed8a058a1d85ec19bd85dc771d7e724f5d7cb2525d76b586dd744e4e4d7202886d702bf77d56e1b5dd5615f69d553ab03d4029aa7d395ba5ad2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d220727dd170931fd12c9509d0a58c92d0a04b2c
  | 8, 10 => 0xff4ee851ff1600c5fea82cddfe02d276fdae81a5fcfd74c7fc9a46a4fc481500fbfa4a8afbd7cab9fb8c9ad2fb7f6cb6fb0f5a8dfaea3f8cfa8ae9a3fa3b72c5f98187cef83aaf27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f4ea3e47f4e5aef1f4d53b27f4a87c20f4873ac1f3af6996f2cdd8a2f16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af06af465f062e301f02010b5efced22eefa70086ef463ff4ee9ef714ee43f5cfedc89cd9ed4cb68ced235708ec49cb77ec02065ceb9a0147eb6e52dfea35130dea205df9e9ece1f0e9c11186e98d012ee955a311e90cff8f
  | 9, 0 => 0xfbb07c3ff98822deddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124015d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x205d832455400
  | 6, 0 => 0x31499310c0000c5264c43050000000000004018c611153000062184454c14000061016200006218c454c14000063115204006218c454c140000000000010063184454c1401d83245530000000000000040188631153000063184454c1401c460416305000018c4548100000620c12040000000430410018c6111530000000000000040081460c9300000018502081000c5264c43050063184454c0000006311520400000000000080000000000010031499310c000188631153000000000000008000000000004
  | 6, 1 => 0x1883048100000000000060071181324c140000000000040031499310c0000000000000100000411248100081460c9300006218c454c1401c4604163050000000000004000000000001000018c4548100000000000030063184454c1400000000000200000000000080000000000020000188304810018863115300000000000001001cc455043000071588304c100081460c930000000000000200000000000020000000000008000000000001006118c454c00000000000007006218c454c00000000000009
  | 6, 2 => 0x8018c61115300000000000000c0000614812000000184058800000000000007000000000000800c920455300000018c454810000000000003000018c454810000000000002000000000000800000000000500000000000000000631152040000000000008000000000003000018c454810000000000002
  | 7, 0 => 0x1935080000000010c104000018445480000000580a200000000045441000006311520000000000384000000464d4205000018c454800000000000001000000000002000000000000100000001044080000000000050000000000004000000000006000011520481400000000a104000000602881400004540620000001050288000000460c5200000000000001400004540a2050000190058814000000000006000005415481400000000000100001844548000000610c12050000000430410000003806200
  | 7, 1 => 0x120588000000415042050000000000008000020406200000000000002c000000000007000001a15480000006311520000000000000100000204952000000000000020000000000002000011535480000000010c1040000184058800000030406205000000000001c00000380620000000003044100000264c420500000000000040000000c1104000000e018814000020416200000018d45480000000640620500000d535080000000000e104000000000000400000380a20500001150388000000064d4205
  | 7, 2 => 0x120188000000264d4200000018445480000000000000200000000204100000460c520500000810388000000621152000000000000000000006881205000000000001c00000000000200000000000180000455142000000000058400000000000001000000000001c000003816200000000000000400003040e205000011520480000000001210400000120388000000314552000000000050410000000000002000001a30481400000000000400000000000080000164d4200000000000001c000000000006
  | 7, 3 => 0x30441000004551420500001150288000000038852000000115204800000000016104000018131081400000000000200000003044100000038162050000000000020000061115200000008103880000000000e104000001a4548140000354d42000000115028800000000000007000000000000800000480e20000000000000040000165142000000000000018000000000002000001602880000000000a104000000605881400004141620000000000284000000000000060000115058814000000000006
  | 7, 4 => 0x200000314c4205000000620481400000000e1040000016028814000020416200000010d430800000000014104000011503880000004645420000000120188140000264d42050000095018800000000000000000001a30481400000000e104000000004841000000480a205000000000001c000045514205000000000000800000000000700000000284100000464542000000012038800000062115200000000000001800000000000700000000284140000000000040000000028410000000000000
  | 7, 5 => 0x11503881400002041220000000000284100000000000010000190058800000000000002000000000001400006541220000000000000000000038812050000081254800000003806200000018c4548140000304122050000000058410000004816200000000000001c0000354d4205000011502880000004540620500000120388140000455052000000000000000000000000000000000e2548000000000c1104000000000000000001500e2000000000000008000000000002000000000001c0000314c4200
  | 7, 6 => 0x80000000000070000000000000000000000007000018445481400004540a20500001854548000000164d42000000115450800000004885200000000000001800006041620500000000484100000460c9200000001205881400000000000700001183148000000000c110400000000484100000038d520000001844548000000000c1104000000000001800000000e10400000550288000000460552000000000454410000000000000000001a2048140000454162000000000454410000035406200
  | 7, 7 => 0x120188000000264d4200000011832481400000010c104000000000000400002040e2000000016154800000006406205000000000001800004551420000000122548000000064d42000000000000008000004854200000001a20480000000380a2000000181310800000063115200000000000000800000000a10000000c54108000000614812000000000048410000000000006000000000000c000000000006000011831481400000001210400000060288000000640162050000000000010000000000004
  | 7, 8 => 0x204100000464d4200000018445480000003140a200000018945480000003541220000001183248140000000000020000000000008000000000007000018c45481400000180a2000000000038400000041406200000018420481400004540620500000d5350800000000006100000001203880000000000000600000000000040000000000060000054154814000000000001000000043041000000000000600000d520480000002049520000000000000040000038062000000059048800000004881205
  | 7, 9 => 0x1151548000000000411040000000000028000000000001000000000000000006041620500000000000180000204c92000000055028800000000000000000000000001c0000264c4200000001901881400000000000000000c1028814000000000008000000000001c00000000000a0000000000010000000000007000000000001c000000000006000011530481400000580a200000000e028800000006881200000018c45481400000380620500001050388000000150552000000115038814000000000000
  | 7, 10 => 0x10d43080000000580620000001844548140000204122000000000000004000000000000000019005880000000588120500001943048140000000000020000000000018000046454200000018d45481400000180a205000001202880000006050c2050000118314800000000000006000018c45481000000000000000001183148140000621152000000184454814000000000002000000000000800000000000700000003044100000000000020000000000010000041504200000000000000800000000e104
  | 7, 11 => 0x1c00000000000100000001244100000631152000000000000004000003812200000018845481400004540620000000c105881400004148120000001150288000000000c910000000160388000000354812050000000000020000000000006000001a45480000003040a2050000194038800000000000002000000000001000000000000000000c505880000000580a2050000000000008000000016104000000e028814000000000002000000000002000000388120000000000184100000610c1205
  | 7, 12 => 0xc53108000000000c1104000010d4308140000000000010000000000014000000000007000000000000800001641220000001952048000000454812050000055214800000046454205000000005840000000480a200000000000000400000000000b0000012018814000041412200000009935081400004540e200000011504881400006211520500000004544100000000000020000000000020000045514205000000000001c000005855200000000000001800003540a20500001950488000000460c9200
  | 7, 13 => 0x11505880000004540e20000001950488140000000000000000000000018000061081205000018131081400000000000a0000000000028000041016200000000000001800006111520000000c545480000004540a205000018c45480000000011510400000000384000000064d4200000000000001c000000000003000018c4548000000164d4200000000000000000004540620000000000484100000604c92050000000000004000045481205000000000001c0000354d4205000001203881400004540a205
  | 7, 14 => 0x18000045481200000000000001c00000000000200000120588000000000c11040000000058400000000000007000001a2048000000604c42000000000000004000000000006000000000001c000000000007000011515480000000480a20500000000000180000000411040000000000018000000000006000000000000400003541620500000953248000000000d41000000081254800000000000006000011530481400002041620000000000000180000000061000000000000000000000002104
  | 7, 15 => 0x14000000000007000000000000000000000000200001154108000000000000000000006028800000000041104000000000001c00000000000a0000115058814000000000006000019005880000000000000800000580388000000000000040000115048800000000000002000000000001c000000000002000000001841000006401620500000160288000000164d42050000115058814000061115200000000000001c0000064d420500001844548000000631152040000188454800000003855200
  | 7, 16 => 0x4000000000001000000003841000000000000a0000000000018000000000001000010d4308000000204c92000000000000028000000000006000000002841400000000000400000000000040000264c42000000000000010000006406205000000000000400000000000200001191508000000454d5205000011832481400000380a2000000000018410000000000001000000000001800006211520000001152048000000464d4200000011502880000006550420000000d5350814000000000006
  | 7, 17 => 0xe0188000000464d420500000121548000000000000060000000000028000061515205000000e2048140000164122000000195048800000000000007000018c4548140000000c4100000000000000800000000000700000c501880000000180a20500000000284100000650812050000000058410000064016205000000000001000004540a200000000003841000000000000a00000c91548000000000000020000006204814000000000004000000e028800000020455200000000000001c000041504200
  | 7, 18 => 0x18000041504205000000e1548000000000000000000000000004000061115200000000000000400003040e20500001054108000000000000040000000000000000003816200000009931081400003040a2050000055018800000000000004000000e028800000000000004000001a45480000000000000b0000000050410000000000002000010443080000004541620000000c503880000000380a2050000000038410000030406205000000000002c0000000000000000194204814000001816200
  | 7, 19 => 0x1a4548140000000000020000000000008000045406200000000000001c00000001610400000003044100000654c1205000000000001c0000314c4200000000000001c00000010c104000000605881400000011510400000000000140000000000010000000000028000006915205000018132481400000580a2050000115058800000000000006000000000001800000480a2000000000000004000000000005000000e058800000061115205000000000000000000000000600000593508000000460c5200
  | 7, 20 => 0x1202881400004350c2050000000048410000000000006000000000001c0000038d520500000120188000000264d4200000008105880000002040e2000000119150814000004881205000000045441000004540e200000018845481400000000810400000c10588140000000000020000012058800000031481200000000000001c000060416205000005415480000000000000700000d501881400004100e200000018c454800000000000007000000e058814000020406200000001a2048000000604c4200
  | 7, 21 => 0x1215480000004540e205000001621480000006111520000001150188140000000000040000188304810000000000000000000000000800000000000000000000584100000464d4200000000045441000004540a205000000000001800003041220500000c531081400006311520500000000000040000000161040000000000000000004816200000011503880000000480e2000000115018814000064016200000000000000800006041620500000811548000000304d520500000c5048800000000000007
  | 7, 22 => 0x115204800000000000007000000000000400000000000000000000484100000000061000000115304814000000000007000001a4548000000000000020000000000010000000000007000000005841000000000000000000000000080000204c9200000000000001800004540e20500000d50288000000000000050000099310800000000000006000000000001800000000000200000000000180000454c1205000018c45481400000010c10400001950488140000650c1205000000000000400000380a200
  | 7, 23 => 0x6915200000000045441000003541220500000004544100000454162050000081048800000000000004000019504880000001505520000000004544100000611152050000000028410000000000001000019005880000000588120500000160188000000000000040000184204814000000000000000001241080000000000000500000593508140000048162050000016254800000061115205000000000001800000000000600000000000280000000000000000000058410000000000006
  | 7, 24 => 0x10000000000004000011503880000000000000200000004544100000460c92000000000048410000000000006000000e018800000065412200000018c454800000035416200000000000001c0000621152050000000304410000046006200000000000001800006401620000001814308140000454062000000000000018000000016104000000045441000000000000a000000000000800000000e1040000000000004000041504200000000e0588000000000000010000115214800000000000006
  | 7, 25 => 0x16100000000000000000004549520000000000000040000000061000000189454814000045481205000000000001800000380a2000000000454410000000000007000000000001c0000000000040000000000008000000000000000000043041000000480a200
  | 8, 0 => 0x48410000000000005000000000000800000000000000000000284140000000161000000000454400000000055100000000000001000000000e1000000000028400000000000002000000045441400000000000500000000184000000000061000000000000018000000115100000000020440000000000000800000000000100000000811050000000354400000000000005000000004841400000000e100000000041040000000001210500000000184000000000811000000000430400000000000001
  | 8, 1 => 0x5841400000000610000000004304140000000951000000000450400000000000002000000032441400000000a1000000000454400000000000006000000005841400000000000400000000484140000000000070000000000014000000000000000000003840000000000000a00000000000080000000061000000000000004000000016100000000015041400000008510500000000000140000000c1105000000004841400000001210000000000384000000000161000000000038400000000085100
  | 8, 2 => 0x1c000000115100000000000001c00000000a105000000045440000000011410500000002144000000000121000000000028400000000000004000000043441400000008110000000004104000000000000020000000000010000000000001000000005841400000008110500000000584000000000d410000000000000080000000c41000000000000018000000000006000000002841400000000e100000000000001c00000000000500000000000180000000811050000000000018000000115100
  | 8, 3 => 0x1c00000011510500000002044140000000c910000000000000100000000000070000000354400000000012100000000043041400000000e10000000000000180000001151050000000000000000000000002000000004840000000001210000000000000100000000d41050000000058400000000000006000000002840000000001210000000002544140000000000040000000304414000000006100000000000001400000000610000000003244000000001151000000000204400000000081100
  | 8, 4 => 0x430400000000000001000000004840000000000000000000000000000000000c1105000000005841400000000000000000000584000000000121000000000038414000000016100000000035440000000001610500000004544140000000000020000000000020000000115100000000030441000000000e100000000000000000000000a10500000000000100000000811000000000000004000000109100000000041440000000001610500000002544140000000d41050000000028400000000006105
  | 8, 5 => 0x45441400000000000000000000384140000000161000000000000010000000109105000000000002000000000000600000002044000000001051050000000000018000000006105000000000002800000000e1000000000000010000000000007000000041040000000000000100000000000180000000000000000000000008000000115100000000000001400000000a100000000000001400000010510000000000000100000000000040000000058400000000000006000000001840000000000e100
  | 8, 6 => 0x38400000000006105000000002841400000000e1000000000214400000000000004000000045441400000000a105000000032441400000011510500000004544000000000951000000000154400000000006100000000045440000000008110500000002044000000000061000000000204414000000012100000000000001c00000000000700000003544000000000121050000000454414000000016105000000001841400000000000400000001544000000000c51000000000000008000000000004
  | 8, 7 => 0x1000000010c1000000000018414000000006100000000000001800000000000400000003044140000000000040000000028414000000115100000000035441400000010c1050000000038414000000081100000000003840000000011410000000000000100000000000070000000350400000000000001000000000001000000000a100000000000001800000000e100000000000001000000000a105000000004841400000000610500000000000100000001151000000000038414000000000002
  | 8, 8 => 0x41440000000000000000000000000080000000c9100000000002840000000008110000000000184000000000000000000000430414000000000004000000005841400000000000000000003044140000000000000000000058414000000000004000000015040000000000e1050000000214414000000000004000000003840000000000000000000004344140000000000070000000310400000000104105000000004840000000010d10000000001544140000000000070000000000000000000115105
  | 8, 9 => 0x30441400000000e1050000000000018000000000001000000031041400000000000000000000000040000000000060000000000018000000000004000000005841400000000000100000000484000000000000020000000000000000000012100000000000001000000001610400000000484000000000061050000000000010000000000006000000031041400000000e100000000000001800000000e10000000000000180000000c5105000000000002800000000e1040000000450414000000081100
  | 8, 10 => 0x5840000000011510500000000584100000000000060000000038414000000115105000000001840000000001610500000000000100000000c9105000000000001000000000e10000000004244000000000000040000000454414000000016105000000000001800000009510500000000000100000001051000000000048414000000000005000000000001c0000000000010000000304414000000095100000000000000800000000610500000000184000000000000070000000434400000000109100
  | 8, 11 => 0x42441400000000610500000004544140000000000040000000154400000000054100000000045441000000010410000000000000000000000c91050000000204414000000081105000000001840000000000000700000000284140000000d4105000000035440000000000000a000000000001000000000e105000000003840000000001210500000000000000000000121000000000058400000000000000000000020441400000005510500000000000100000000000040000000304414000000000004
  | 8, 12 => 0x284140000000811050000000048414000000000004000000045441000000008110000000000284000000001141000000000154414000000016100000000000001800000008110500000003044140000000000000000000000018000000000004000000003841400000000000400000000484000000000c51000000000000018000000000004000000000001800000000000700000002044140000000c51000000000038400000000085100000000005841000000001610000000004544000000000d5105
  | 8, 13 => 0x1c0000000000020000000150414000000016105000000031441400000010c104000000002840000000005510000000000000140000000161040000000000010000000000001000000004841400000009510500000000484140000000c4100000000000001c00000000000700000000484000000000061050000000204400000000016105000000005841000000000e105000000000001c000000104105000000000000400000008110500000000000140000001151000000000414414000000115100
  | 8, 14 => 0x28400000000000004000000000001000000001210500000000000180000000c110500000000384140000000000000000000000018000000016105000000005840000000000e1050000000048400000000000002000000005840000000005410000000000584100000000541000000000000018000000006100000000001841400000000e105000000045440000000000000700000000184140000000d5105000000032440000000008110000000000484000000000000020000000000008000000000005
  | 8, 15 => 0x1000000000000100000000000080000000000040000000000004000000006100000000030441000000000e10500000002144140000001151050000000038410000000000004000000000001c0000000551050000000454410000000115104000000002840000000000a100000000000002000000000610500000000000000000000000000000000454414000000000005000000045441000000000a10400000004244000000000d5105000000000000800000000610000000000584140000000c1105
  | 8, 16 => 0x30441000000011510500000000000140000000000060000000000018000000000007000000005840000000000a1050000000038400000000000006000000000001c00000000e104000000000000800000000000000000004544140000000061000000000410400000000115100000000000000400000011510400000004504140000000000040000000000008000000006100000000000001000000010c10000000000284100000000000040000000000004000000055100000000015041400000010d100
  | 8, 17 => 0x31441400000000a100000000004841400000009510000000000584000000000c9105000000000000000000000000200000004344140000000000060000000000028000000000004000000045040000000000000200000000584000000000d51050000000000018000000000007000000041041400000001210500000000000140000000000060000000000000000000012105000000000000800000001610000000000584000000000c4105000000031440000000000e1000000000000008000000012104
  | 8, 18 => 0x2000000011510000000000284140000000061000000000028410000000000000000000042441400000000a105000000020440000000000000400000000000140000000000040000000454400000000000004000000001841400000010510500000000284100000000d4100000000004841400000010410000000002044140000000161000000000048414000000000006000000000001c000000000006000000000001400000001210400000000000180000000000050000000000018000000000002
  | 8, 19 => 0x284000000000000010000000454400000000006105000000001840000000000a1000000000028410000000055100000000000001c000000016100000000030441400000000a104000000004840000000000e105000000030441000000000000400000001504000000000121000000000000010000000016105000000003841000000000000400000003044140000000121040000000304410000000000006000000000001400000000e10500000000384100000000061050000000454400000000081100
  | 8, 20 => 0x28400000000000004000000030441400000010d100000000025440000000000e10500000000000000000000c4100000000031440000000000000600000000000100000000c5105000000004840000000000000200000003044140000000161050000000000004000000000007000000030441000000000e105000000003840000000001210000000000384000000000061050000000038410000000104105000000045440000000010510000000000184000000000000040000000214400000000000007
  | 8, 21 => 0x1400000000000200000000484100000000d410000000000284140000001151050000000000010000000006105000000000000400000001210500000000484100000000161000000000454400000000000006000000000001400000011510500000002044140000000000060000000048400000000000004000000000001000000000a100000000000001000000000e1000000000454414000000000000
  | 9, 0 => 0x1400000000000000000000000140000000000000000000000014000000000000000000000001400000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000001400000000000000000000000100000000000050000000000010000000000005000000000001000000000000000000000000000000000000040000000000014000000000004
  | 9, 1 => 0x50000000000014000000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 8 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 9 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 10 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 11 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 50 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 92 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 92 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 451 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 451 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 309 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 309 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282365415603375341863193736835497984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111040__k11_aux

theorem PEqualNP.Outside.V_meta_111040__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603375341863193736835497984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365415603375341863193736835497984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111040__k11_aux.upper, PEqualNP.Outside.V_meta_111040__k11_aux.lower⟩
