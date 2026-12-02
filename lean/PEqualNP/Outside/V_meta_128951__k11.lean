import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128951__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03fc03f
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x22222222ffffffff22222222ffffffff22222222ffffffff22222222ffffffff
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xc03f0000c03f0000c03f0000c03f0000c03f0000c03f0000c03f0000c03f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa2a2a2a23f3f3f3fa2a2a2a23f3f3f3fa2a2a2a23f3f3f3fa2a2a2a23f3f3f3f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x22002200ff00ff0022002200ff00ff0022002200ff00ff0022002200ff00ff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xc03fc03f00000000c03fc03f00000000c03fc03f00000000c03fc03f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x80a280a2c03fc03f80a280a2c03fc03f80a280a2c03fc03f80a280a2c03fc03f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x80a280a2802ac03f80a280a2802ac03f80a280a2802ac03f80a280a2802ac03f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(8, 0), (6, 2), (10, 2), (6, 4), (12, 4), (6, 14), (10, 14), (12, 14)]
def r1sG : List Nat := [8, 6, 10, 6, 12, 6, 10, 12]
def r2sG : List Nat := [0, 2, 2, 4, 4, 14, 14, 14]
def mpG : Nat := 0xff
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x85e576da8460b84a755630e6
  | 3, 0 => 0x8460b84a74567b5861f8bd761d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141682844442a2b54020200055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13244882
  | 3, 0, 0 => 0x112509a98d587603
  | 4, 0, 0 => 0xac3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x45ba6ed5d52a2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f8e61fe0e01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_14 == dom_14) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (16, 17), (25, 17)]
def r1sG : List Nat := [8, 16, 9, 16, 25]
def r2sG : List Nat := [0, 0, 1, 17, 17]
def mpG : Nat := 0x1f
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000c000c02020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 4 := S_25.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(32, 0), (34, 2), (35, 3), (32, 33), (35, 33)]
def r1sG : List Nat := [32, 34, 35, 32, 35]
def r2sG : List Nat := [0, 2, 3, 33, 33]
def mpG : Nat := 0x1f
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ed4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60dc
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

def isoMv_41 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_41 : Lower dom_41 roots_41 goal_41 4 :=
  lower_iso isoMv_41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (6, 2), (10, 2), (18, 2), (6, 4), (12, 4), (20, 4), (6, 14), (10, 14), (12, 14), (30, 14)]
def r1sG : List Nat := [8, 16, 6, 10, 18, 6, 12, 20, 6, 10, 12, 30]
def r2sG : List Nat := [0, 0, 2, 2, 2, 4, 4, 4, 14, 14, 14, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 3
  | 4 => 19
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x785276ef6d0e2f0a6253bb70
  | 4, 0 => 0xc8c87686c454ac5ec1a2df73bd212104b8ae3f5e943eba598f157d728b35cbec708105296e5744096d0e2f0a564af058221fd85920d6c35a1b9aaadb19065d3c16d5ecb4136c72fc08b8b621
  | 5, 0 => 0xecbe9476aeb30c78ad69f7798908f2205afd4e8e571d9d083c68d645360efcfa16db907415927b75
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888890101010002a802ad50055002a2a2a2b55540002aa02aa040004000
  | 0, 1 => 0xaa88aa89100110008080808505050502222222355415542800280051515151
  | 0, 2 => 0xa080a08115151516a2a2a2a05050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2194c441988203
  | 4, 0, 0 => 0x11226411e05411170413c864111c64110c541118340088331118d4130c54008c53110cb4129274111074104864110c04
  | 4, 0, 1 => 0x112674112504110c34
  | 5, 0, 0 => 0x261ca82230f050088782089161d44f230ea2230ee5111872a888c399402230c80008863
  | 6, 0, 0 => 0x111874
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3c9241b6e496db892f6d800
  | 0, 1 => 0xf7da084c0de44c3fedc40de7
  | 0, 2 => 0xd64b3fffc21b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1cf000fff000ff000f00f00
  | 0, 1 => 0xf1cf000e0fe00e3fe0f00fe3
  | 0, 2 => 0xf00f1fffc01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 3 => 7
  | 4 => 21
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe3f754afc9e71db6c22cd8f697bfe8ff72d0f09f442f97ae15927b75
  | 4, 0 => 0xfdcf2a57e17a4c91db700631c9005fefb32cb90e8e14aa128dc4b6198d8000328c7ba11a844ef03b837db7456ec91c396aff7ed963a7ba1b3a3464c838eb4fc924531d1e1c9e52091b553d0a178ce0f212a03f70
  | 5, 0 => 0xe73d0e26e17a4c91c9b6fb73a757d74d586372364f65886136e74ff5268f6411075bf78b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8400000c20000401000002080000284007080401000a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x48040
  | 4, 0 => 0x4f354e4d244e571a
  | 5, 0 => 0x7ffffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(32, 0), (6, 2), (34, 2), (7, 3), (35, 3), (6, 4), (36, 4), (7, 5), (7, 39), (32, 33), (35, 33), (35, 39), (36, 37), (38, 39)]
def r1sG : List Nat := [32, 6, 34, 7, 35, 6, 36, 7, 7, 32, 35, 35, 36, 38]
def r2sG : List Nat := [0, 2, 2, 3, 3, 4, 4, 5, 39, 33, 33, 39, 37, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 33
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeb480d0be7213d63e0b267d2db6b3943cc4600a2cb872bd7bd03a96dbb4da4f5b96977bfb0fcbe19b08d0e06aecc27eba71197399ee81a7f9b5b931980d1255b7ea6ce1f756fea856fd3505d6ec2c0b36ebc81c1630cbc9352b7160e4fbc77113e9727f5378479d73694e472366dab3b2ffd691d222e0d1219077d4a0d51792a0cc47299
  | 5, 0 => 0xe8dbe48cba6e77ceb6f5a4a5a7119739a58940fe9b5b93198fe2317a8ac538fc76e5fe7b708f56696ebc81c1661cc8035e2627a43e9727f53bfcf2ea385d57c42b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa3300000033c0000000c05500000055ff00000000f0000000f0cc000000cc55000000ff
  | 0, 1 => 0xc0000000caa000000ffff000000aaaa0000000000000000ffee000000ee8800000088aa000000a0
  | 0, 2 => 0xcc000000c0ff000000cccc00000000aa00000088f3000000f30f0000000fc8000000c85500000000
  | 0, 3 => 0xfc000000fcfa000000faff000000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18a2741882e411ccb41882c41048b4188304184ef4104eb4105cb46882c41058b4189494188284194e64184a44188204
  | 4, 0, 1 => 0x19cd24184ac4184924194e9418886418ae74b0aa741883441cce64094eb4185924188e641898641882441cc27409e4b4
  | 4, 0, 2 => 0x1d4a74
  | 5, 0, 0 => 0xc4732586209d403104883c882751882722806209d303104ea01882c418827328c413b140209d683128275188353ab46209d46209d6a3104e95
  | 5, 0, 1 => 0x6129d07a104ea0184f24
  | 6, 0, 0 => 0x188274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x366124186ab267f9571eab6fb3ef
  | 0, 1 => 0x3050dbaff74c1006aadbe3660d98
  | 0, 2 => 0xb6fbfffb050d98cface15b6eb245
  | 0, 3 => 0x3dfef7ebfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe616e1a400067fc039e0a4780ff
  | 0, 1 => 0x7bffffe63f0003fff9ea463f80
  | 0, 2 => 0xa403f1ea403f18ff8461fa460000
  | 0, 3 => 0x39feffe3fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 9
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb15505ef027716ee8dbe48cd8a9a924b6f5a4a59b62dff776e5fe7b6d592d152bf21732
  | 5, 0 => 0xc4a547d2a7717904a25e479892bf07eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_41

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_46 : Lower dom_46 roots_46 goal_46 7 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (9, 1), (6, 2), (10, 2), (34, 2), (7, 3), (11, 3), (35, 3), (6, 4), (12, 4), (36, 4), (7, 5), (13, 5), (6, 14), (7, 15), (7, 39), (10, 14), (11, 15), (12, 14), (13, 15), (46, 14), (32, 33), (35, 33), (41, 33), (35, 39), (36, 37), (45, 37), (38, 39), (43, 47), (45, 47), (46, 47)]
def r1sG : List Nat := [8, 32, 9, 6, 10, 34, 7, 11, 35, 6, 12, 36, 7, 13, 6, 7, 7, 10, 11, 12, 13, 46, 32, 35, 41, 35, 36, 45, 38, 43, 45, 46]
def r2sG : List Nat := [0, 0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 14, 15, 39, 14, 15, 14, 15, 14, 33, 33, 33, 39, 37, 37, 39, 47, 47, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 48
  | 5 => 626
  | 6 => 1112
  | 7 => 331
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf2c614bbf128dce3f00eeb01ea09faffd5b916d5d0f23971c9c804abc3f4b420c36e0835c2a10639be46b6d0bc369452bab8b289ba003b57b9bf0175b80da5e3b6cc744fb512a92db20a03c8a79d7cec9f6635959bffe60d9aeb18e691c352dd8cc465037e78c3d37a2903d879790c1e6cedd831658b1c1663e9ee785bdc6006581e7a6256e6424d525e8cf24a23560543b8d97e3d5e5aca343bfe6634372d672dcc4d5a1de00e2819a81d5c18ca20c617974b2914b1fccf1428c8f502c915e9
  | 5, 0 => 0x15b9e1f3158fbda115388ebc151dfcb91457ba43141f93ff13f7efef13cc3d5912f13c501296a7e51265ac17122f3a80119693d1117ce98c1096475e0fbb3e6b0f9b16420e9256370e56ce0d0e16df200db3bccd0d869ae70d5325160cf534310cf301f80c8162020c6aef6e0bff5b700bacef850b9a7c4d0ae59d170ae3d0b10ab94ae50a88dad909a3ee940996946c0957a949092c718508d636f408c9dc4108c35f0008865ac80829f41b07b792dc0790d9fe06bd4467069c9c9f06441ea30631958a058fffd8056b8507054c7e5f050f9d1404cac7da047dcff404350ead03df37fd0381a5c102358f0c01bc6948017b85d20103636200ca7911003e24d0
  | 5, 1 => 0x2eb5d9502e4fc5ed2dd6a0292c8d796e2b4efeff2b42706f2b18045b2aba5d832a1236152a05c55e29dcf1ca297918f72899ebd2285ce79a280f1fa32805c413278716e727375f1d271737c525d6751525b43f3625b0f9f0242c5b9e2258a841224cd0b3224589f5223b974f21746d5f214990ef213eb13d20c6646920c261c1202a8d371fb218311f94d2af1f868e291e52f14b1e3d8d4e1de6cd981dc51b581d69d7491cf0b1851cc7b38f1cbddb521c82e6021c50a1dd1badf5361bacc3d91ba0c26a1b4965981b2038b91b1ac3441afb622f1a3d97ed19d612ca19a50bc118df6f9e18b3915118932a53176575251753f3e4174fdaa5171e0da815c739da
  | 5, 2 => 0x45f2b44045aa913a4580a25644f265b144e34e1644dbc61344cbefcf4466673642bcbe454141485c405c495f404d91c63ef86d703eef83c23ece6a8d3ecd4c473e6644163df3dec13dd1995f3cb993013c66ae403b8cd3333acf56263a70b8153a3508ba390ab07238d3c0fe387b381438653e51379868a4376910c036fd826936d6c0a836b4d8ae368e5d12365ab2d1365461733642b31c35906ec5357e763534ed2f7434d953fe34b22ed1349407c033db2fdf33a72104339ba2cd337334fb32b8e24d324f0b4d324bcc6b323cd9053205c7523201f2cb30b6ea74309806d5304f458e3036b7ad302e43bd2ffda0402fc89ec62f91cb3d2f32efc82f13ed72
  | 5, 3 => 0x64b0666064ac047d6322288f62ef96d2625ce9fd61ba80df61743238612d55eb60ae3ea16024d1145fd6379c5fc8f8505f4988c85f40a30b5ed4fabb5e65da535e4f27c05df106825dd534a25dc5341c5ce2257f5c50ee8e5bd094d15ba1f27d5b1bd6f45b17c3695ae092cc5adb0c1d5ac31b05583bcb2357eddb3e57c939335739ac5756ba3e165664e9e456313fa355a52bf255982e0b5552414654dee97c548f5cca54664799537a475752a4f32751dbff33511d7697508d7746500d447f4f0ddf7d4ed3af7a4e9e0e594e6c1dc24dc004ff4cf21ea74b678d5d4abc3ce24a3246954a1658fe49df523949b8423e498614c548f30a40474473a0472c4b50
  | 5, 4 => 0x7d9948627d2b268d7d25cd457c92cc167c4c576a7c47690b7c277b607b7a95197af263c67a40293578dc4ebc780fbf76779fc60577627140775defe176c3c1ab76740ed176697061764aa12376397b38756f93a47528ce187528bb9874c0493b747787f4745f7e0d74404538730ded3772d63a8672be03be7278085371fee28f71da03987182d48f7176cb7270afb34270388f026ff0b37f6f4046c16ed6f5266e85eb1b6da15b5d6d6005b56c093b316ae8a16e6aa51ff56a1a444869fd547768d3c9e268c3edda689a491667e8ab3f67774c2d6702d82266e98d0766b6850a6660ec1366436e3e6638292965fbe79365b50b46659cafc56566f3a3650eaa1c
  | 5, 5 => 0x9bcf86e59aeb18e69acb45a79aa84f999aa021fc99adac649944e07a98b79f3098247411961fe73d94de24bb949aa34294202083939cbeb69399bc0c938901ce92ad69c392410209921878a291e5f15791b0906a9187edc39132b29f8f1994e68ea549158e1de6b38e07949f8ded4a1d8d90c3478d6f7cd88d17abdc8cd96a688c4ca79f8c1586e38a7bacc78a6375768a2de4d08884bb3d878bd67986db470f8686fea8865f89d185922f42858f8384853c440584e536ee84644f2284600a3083fb8df583bf3281820646c281a43a978128489e811d872480faedff80034ba77fa6dc4d7f8633d37f0b7d317edbc1ef7e25b4927e225af07dc8f4337d9c75aa
  | 5, 6 => 0xb0bfbe3bb0987514b083eb22b015c4d6afb9cd7baf10e3d4aed106f3aeb12c28ae9841afade734eeadc3d6efad675019ad47bf7ead1524e0acfc0c48acb09542aba4d9f2ab8dfa14ab11cf6daaff7e96aa892e79aa780c19a8c50b84a818a5ffa811796da7c7bd04a78c522fa762634ba73db443a70644b9a6f43a1ca6c877d1a6a499d3a6852c63a6802190a65d8b7aa64c6c66a58b2f1ba4f6859da4f61575a4db8372a4d68107a389c412a36abd6aa264d804a21fcf63a1fd7708a1fbd717a1b0f378a17ac769a07930f4a0720ef89fef967c9f758fcc9f60f8a99f5cc0a59e9b53f69d9f81059d44bb969d1fbaf49c6958e89c4e7e0a9c2876279bf17b99
  | 5, 7 => 0xc9cfe914c8eb5203c89b9856c856ee56c842ad08c8240469c75b357ec6c31b17c69dc096c67b26a5c64404f0c5a9481dc4e73969c3ec2b64c3d45178c3cf38fbc333bf97c2fa7688c2c879eec26efb4bc1bbee8fc075d069c04fbdc6c02e0b86bfb6f597bf18e0f0beed13eebdb255c6bd343934bcf9d14abcce9844bcbe0081bc710c4cbc4b0027bc01c452bbeba6a6bbc8086bbb01aa66baa33ae7ba90f475ba81ab21b9e7fe60b9aafa28b91b6d4cb859f61db7b6f338b75cbe64b6c0aa71b69de455b648088eb5fc7588b55b4466b546aff8b53c4cb3b4eedefcb4afc410b4404de7b41cdbefb3632d1ab32f3dddb2ff378cb2162efab1fdfaabb187c54b
  | 5, 8 => 0xe4cd7a16e410f34be3dd81ade3531b91e314fa40e2ad2aa2e2a19607e2a139b9e1a4f900e19985ece1375abbe0ad640de052c0fbe03026fadecb6636dec86462de7fe4dfde3065dbddb65e15dd384654dcafa560dc9e2203dc47991edb3bc23ddaf6e5f4daf353fcda14125ada0162f4d9be8b32d975c8f7d9066721d8b090f9d8aba34ad819707fd7e2e9ecd7d71960d6d0aa3ed6a71676d5b6a7afd423edefd3c59141d2d48995d2629d34d20f78acd1a6cc5ad1104c56d0f5ba53d02c7245d019d018d0074f82cfa3faf3cfa0c41fcead0a7bce2b5e3acde6ddd1cd4a7737ccc40849ccabb9c4cc971423cc6e04f8cbdf156ccb3a9cedcb038975ca893b43
  | 5, 9 => 0xffc3db60fefdcd7afe517b66fe1040c6fdd967a5fdd33c8efdc986f9fdaa3323fd5ee216fc3406f9fac7415cfa7023d1f959f1a7f74a4020f6acffcdf691db52f6762cb8f602c0ebf5b6bd54f55d3e48f55a367ef5247a5cf43e073cf42aff98f41b73b0f2ab1667f1b5a9ccf13d6746f0b9b3cff002ff17ef93be55ef8e4205ee5071dfee23610ced91394fec499580ec205da4eb86adcfeb831a28eb3323efe9cd61c2e93e3916e91ec803e8653708e8536749e7706930e754d8d6e6d82a09e68d1a6ae562b2ab
  | 6, 0 => 0x102112420ffa72b80fe6b86b0f9401e00f8615460f49110e0f3319780ef71fbd0ee1d0e50ecf7e430ebd3c3e0e10540d0df09feb0d9603a90c6aef6e0c6266cb0c59c0660c41349c0c1b28770bf24d490bbbcef60b9271df0b504e090aa8827a0a7363370a6f6a620a350da90a325a5e09cc2b73098b4d3709820d310923517c08fee58c08e805ae088e2722086bdb0707eae88b0761e9020759537606d7d66a06bd44670681b7310620cd1f05eb91c2057dbf28057b9d40057104a1056b8507052d832804fdd90004bf074c046b55f7040b2c050407bc5e03df37fd029534ea02358f0c020e64a7020b6cf901c60fee019c759f017d83020171f03a01675cc8
  | 6, 1 => 0x1dfb868a1da9c9601da25f031d43eef41d3264b11d2777031cab684a1ca526cc1c7437ad1c2f5b641c0fb4e41bc9bf551b9b480d1b6a0f0e1b3cb2331b130ee71b0ac53d1afb622f1ad010b41aae3e671a787dd21a53dce41a4d739c1a3edc911a2bff041a2ad3771a0f20a519fcdcbd19e066be19a50bc11979b26d195bcfec192499d2186912ff1821ab9517fd468117ec674a17cafa641765c105174209fa171392b21700d79216f9767916dcb76216afde9316934367166de8e615aa106a155ab9b11510fed2144f80bd14313dd813f7efef13a479c813170dc11298a23e1265ac17123f239b12073fd511b3028c115be935110ad0fb110a812c105f4338
  | 6, 2 => 0x2cdde00d2c478f282c38f39d2c304d382c2ba6c32bf6e8582bc6c4902bbc17cf2bbb15d22b4448672b04df932ae8c2a42a7baee52a393c082a1e13e32a05c55e29d465132976bc8a294aa1af28f9de4e285d950f28543e8528436f9228411f102827061b27db42b2274709eb272ff8042713bac326a0d28e2650b18b25f19b1525f1402225d550ac25c6e23625b0f9f02565c5342515808c25040ffa25013f4b24c2ec5424a6d4302445cec323edfdc7230353b722d62d0a22a4b1e521eaa55f21b05b8f2168edd52148ada220c8034720976a3f206c411a2034f6f52034cc341fed9efe1fe544b31f9ac4421f17085a1f15fa291e2cc11c1e1cfc8a1e1b95bf
  | 6, 3 => 0x3ad429363a9251ee3a2920ed395f67d4395144c7390ef9d9390e616638eef05338355f58382f45d837c7b7be37a4360f3743fd21371896cc36ea1f8436a8525936988b103689a1433631a2ec3605aee4356d0a81353124fa352dd89034f9426a34a85e033487447e3421f46e3400e6f333ccde0933ada9fd3354c25933536c65332042ca3310b3493301db31327bce6b325198d43247daef323b040032332e1831fb910d3169ae3c31402d1a3101b1fb309ce17b308ecb7030698f8d305d61bf30378bb4302e952f30198ffc2f7931982f7077ff2f03f3fa2e988cb22e7cf7932e4fc5ed2e214ea52dbd3bfb2da828e12d532f8b2d20e6362d1df0f32ce54a6a
  | 6, 4 => 0x49f357ec49bc95e449994707493063fe4917ab9b48dd25c24829ebc547e85348474473a0472d45c8472788b146ea479546c87548465417d64625a08e45e89c5645c70ab445bf42a2459c1d88459a32a04590cb5a4508c8af4417387d440e2f8c4404bd6143eb9c0043d9318343816087437b46e1432dc99342bcbe454299dca0428496d3424d3f27420694b941eb1f4541de3a0f41dd34c9417aee89410d8f9640ad272b4005a8fa3ff734913fbbd1853f63e6a53eff049a3e9f29303e9166553e05356b3dedca803dc740113c19cd8b3c19bdd03bb3e7dd3ba884183ba04c273b7905f03b71d4df3b6bce423b5789ec3b502d9f3b133f053b0194273afd2325
  | 6, 5 => 0x58f816ee58727c85585683185829b9c857ed591d57945add5782347d573bf773573913f757063b5156f5181f56ea267d56d3635a5691f74f5619e38e5601bdda557c877c55439753551ca6af54c2737d549c52a654706193545da673544954a854070b6753835dd45329f93752dc314052d8680352b15e9c52a77b93528e6f0e525d8373523f566b521e67c151e293755184b15851757f4a511fe0d850f4d22150dd23355050a645503fa742500522014f9403b04f80eefe4f3c12b54ef7528f4ed0af5c4e2b56754e1fc6384dbaf5b84d9be9ba4d4b93e24d09940e4cf47dc54ceab44a4cbe39eb4cb46cdf4c5188044c4f03154a9409a14a37336b4a10531f
  | 6, 6 => 0x6793ec5b67341cf7672d01cc672002f566bb41d166867d1f665f90e966459166663472cc6621d627661d6a9a6616cfa2659d6e706591303b652d822b64c8b1ab647f185d643589ab6417500163edc54f639e2a3d637f0924634443056304566562657a416243d82561ff62d061f5c0996190f019617627c16159e8cb6128520d60df8e6f60bf0399607463d35ff763025ff201bb5f8b66bb5f7f8cde5f4ea8085f40a30b5f3bcd5b5ed5916c5e75b6025e5315dd5e220fea5dffffe75d83e51d5d6620b95caf4e7f5c988bbb5c518a525b6aa49d5b6a4c605b0b85175ae93ae45ad820f95ab8edb05a95b0635a8973355a6795f75966bcbc59386c4158fc99d5
  | 6, 7 => 0x75fd119c75ed35ed75dcd5777553144e7523b3c6751b54307513a54f75082a0e7446ee6573dc9feb7393cc027372dd2a72ff181372cddf6d727e086572780853723fd76f72055ae071095d1870ea665c70cb5ef370c5a01770b6bc1b702733177021fbd970004ba36ff0b37f6fc353656f577bd06f129f876ed6f5266ea87dde6ea3f14b6ea190fe6e1112766df6530a6de0e0876dda5ec46d91828a6d828dc86d2220b46ce020e06c512b576c2814d66c1bc1516b849b0a6b7e1d866b7cec296b62c7516b3bfd296af061096ae0a6816ab0ed606a8a9e7969753411692981b168bd3f0668a5529a684b01506845ee99683ddc4b681479506813567f67f52c06
  | 6, 8 => 0x81dcde95817b0ff2816493d981648b4d80bd0e778006dffd7feb15de7fe2577f7fc88e8d7faaf1c17fa6dc4d7f62b4217e9f9c477e5114ff7e156ef57e0350ec7df175d97de20a7d7dc640e87d31d4147d0f09027cf4cfdc7c9cfee07c6409b27c5da1be7c382e607c2d5c337bf4fdf17bde9db27b8c72607b8a7b787b86ccb67b6395e07b40d9327b1f274f7ae1eb097ab1e3a97a6f9a687a6073d47a39fd1979f5846c79d8852979d52c9979aaad77796f93887904eb2b78f553a778d3c20578d0a06978cea3c078a8d4d97849095777d5ec637753648a774fad62773930c1772f8192772912e676e5e8d476dbe08576d19b867663466676397b387634a673
  | 6, 9 => 0x939cbeb6934bd77f93041a53921878a291cbeb6091b5f408918396a7916dcdb690f5ae67909c2ce99077457b904fc08c8fe17df88fbdd8338e5f75d18e508a318e3be9d98de4d84a8d90c3478d744d488cce41ce8c522e2b8c1ce0248c0fe4ea8bd803db8bacf8b48bac94fe8b68dee98b55882e8b1289fb8af0b7ae8a877a328a7c5a3c8a56e6de8a37eba789e7850888dad8c2889245b9883566a18814691d87a2f95b87560bf9872d028e86d3249186a4ad49868500fe866493f0862adb21862489c385f3f76c85e8e8918587355684a97c4e8472cb3984643010845c1ecf831acfd782fcd50682ed9a3b82ed4aff828b064782890a9d821bf4bb820409e0
  | 6, 10 => 0xa1da96b2a1ac2783a1704155a13deaa7a0e71615a0b02b82a09773739f115b0f9ebac1659e9b53f69e5762d69e311d439e221e8b9dc749459d69bf6e9d6274109d3d8a0b9d2059549cf2ee639ce595d49cb1171b9c52790a9c2876279c2757e19c03e9059b77b64a9b4ff8989b4dea5b9b01eb149a1089eb9a0c505d99abb96b993f93ea98cbe07998aa4ed79898a3f99885e8d9987f61ab982961c09824741197d9b54d97b7a722978bcfae9750f7ba974fea2796bc75a69675c8b5960b4c0295f58311957ac23e9572319295510287953b45e1952f78769505659b94f2743e94c31c5a949fd8e4948a1078946490149430cc42940a8d0d93cbbaea93c8b2be
  | 6, 11 => 0xb2ff378cb2daa725b1ef0574b15c7dfab13e9bacb07e66f1b001872dafa65fecaf7a2840af170be7aeeb5503ae966fb7ae8418a5ae704d31ad9546d3ad675019ad4ada1aad1f0b18acd85a90ac808994ac2116deac0f1778ac054cbfabfa26f0abf98d2dabf819f3abe0abb4ab52b9b8ab044efcaae7ebb9aa1d87cdaa11d646aa0e7879a9fc634aa9e897d6a94c0af5a9415dc4a92730e9a8c52d0da8205ca0a7fe4030a7fb1289a7f8382aa7bae2b5a7996183a79633a7a78c522fa750faada72c98cba671682da6280709a5f7f6b0a5bf7563a5b4b164a589ca69a56c33e4a54fe0e4a49e7f3aa45f851aa3c3736ca36e6f7fa34bc233a2869209a225fb69
  | 6, 12 => 0xc2fa7688c2ca8f84c2c6cc47c29dbc62c2942073c216282fc18152fbc1557cc2c1374b68c0f653c9c0bda2e7c07c3429bfe2e99fbfb6f597bf887e4fbf67b4dfbe9c9e2ebe7e781cbe78a512be623f7fbe56136bbe2defa8bdfd6effbdf8ab5dbde62241bdb0e0cfbd9dcd88bd4c104fbd3900e2bd2d2d91bd2303eabd0703b0bcf6e626bcd533e6bca2d123bc9aaea5bc865b24bbf5bbecb9f6c2c1b9e8d267b9aafa28b97c82e0b86f30cbb824fd7db7fea5c9b7f046b8b7b061ddb7625c80b74a6235b6a80914b6711dbfb66819d5b642a677b625d094b5d0bb12b58468efb548be64b4faf66db4d30745b4c7c63eb47ea4dfb47c2ccdb4740b2fb3a247bc
  | 6, 13 => 0xd150d113d10d5f1cd0fd9281d0cb164fd0b7e329d068ad31d067ac10d04a415ccff923f1cfd813ffcf91214fcf565c23cf4cbd80cf46d03bcf340f32cec1e1d5ceb8b07bce5cafe9ce46da03ce3e9c92ce09bedccd6970b2cc1c7fbacbd69ce5cb716e96cafb66f7cacaad48cabf1ae0caa5aecfca69dbd5ca4432e0c9bf24a8c94b37bdc93e3c83c917ea96c9065b74c8bc95dac8ac770cc842ad08c81435c0c7ff2b8fc7f6e972c7eccc91c7853e77c76a2f79c763b952c715dca1c6d3811ac6c2c46ec6443721c5775f3bc559cacbc542c0b6c4eb5f49c4d157c7c49a228cc468a4f9c44398a1c4152159c3c8a28bc39a003ec355f32dc3224f05c30f16e0
  | 6, 14 => 0xe2dcaef4e2d48ce6e2a11c56e2112a59e1be5abce1b373f4e19e9fd0e190cff6e10dd83ae0ed3e26e0bec6dedfe511e1df2b0703defe4631dede920fde5f7109de38cc51de01ee93dddb6fa5ddd3fbd1dd60eb97dd091a9bdcf34483dbada215db6f715bdaf353fcdaccf9bedabe0fb1da5f1659da548d51da339dc6d9ff7751d9d977f0d98186fad956cdc0d9530fb2d94d0915d8faa5b2d8ddc3c2d8941afad865d07ed82c6218d78115e9d75bfec9d6f034acd6927b3bd64335e3d6413f02d6169a2bd5be60e0d5710815d557b959d552cbaad5113fb1d4b7fb7bd47802f2d42978ffd3cbb645d39864c6d2c99f3ed2917437d27a6097d20ac5e0d17462e7
  | 6, 15 => 0xf023e5e6f020ce2eefbaf894efaf8874ef72843cef4c642bef45b81cef1d5d0def0a9c04eef2025fee8cbe39ee45ca33ee333cbbee109c96ed946b83ed744d5bed54e805ed4ed9fded2f832aed0d525becc9bbcdecbd7b82ec99b6fdec1ea65aec06e3c7ebc1a3e9eb9faf35eabb4136ea99057fea95a7b2ea704a4ce9b4c065e9b20ccfe97dd4b4e8bd0804e88e90bce887c780e87f6763e864dc9ce7d5b861e7b2acc4e78b5c30e787f06ae6a5b6d3e6995140e692fe9de68eb094e610f9a2e5dd4eeae5a9c9c7e59a62a8e5734da4e56a6bdce5662d0de4bc4dc6e46acb92e43552a9e418dcaae406db61e3f4c537e3f47d4ce3f048d3e3eeff18e32707ba
  | 6, 16 => 0xfcdfa76dfc8a108efc62677bfb952e21fb929e52fb2154dffaf983e2fabc845ffa996025fa76e6cafa483469fa3893d3fa1139a2fa0b22b5f9f87a7af9f57e75f89533d4f885d502f7f87894f7e613a2f7cee0c7f78ba577f711396bf6d951c1f694b1d5f67e0070f674c223f62fe155f5d4d24af5d38398f57e7fabf5744e06f570c51ff55b576bf54eb6f4f51a4ecaf4c6adedf4b68045f4a6a957f47d9263f461457cf43885fff4070372f39f7558f379b7baf33f4e4df33ed84bf33ae5baf3147394f2015edef1eff7b3f1e3ad33f1ca699bf1bd8939f1855c63f175f107f16b36b5f14d1ceff105962af0f26d41f09d89fff088b666f0495944f02d8f25
  | 6, 17 => 0xffe5ed26ffbb9eb3ff72f83bff5c4f38ff3b239eff34b605ff206946fed4d303febb98c6feb51ee1fe92a2defe617804fe5e6f02fe4d396bfe461d0efe35fddbfe24fcc1fe1114cdfe0a371cfdd33c8efdaa8bc2fd50ea31fd3b7238fce54d30
  | 7, 0 => 0x2ffa94c52feb7fd12f41e4922ece6e812eaeba5f2e6961b52d532f8b2d183feb2ca0dbd52ba0e59d2b3f99ab2a8e380129ce8d862966ff6c2835f8ce26cd203e23f7e92421de4b082037d4601f7033c91e8492181d13697a1c8c6d131bd883b61af698e81a50f1c019fcdcbd19e066be19898e1c17e3da93176629e416b4c83a167dd83814bc681a140214ae13c2256f137fdc2e12a2c9fe125502071172235911517b4b0f49110e0f37dd2f0f1082c50e7023560d066b980ca19b180bf0396e0bde243f0bca58cb0b101f82097b2278094cab3006a6168f06779f470641460f062b20790612cec705616d1d053fdb7b0514ee4f0352024a02a51099008b727d
  | 7, 1 => 0x5ec168625cdb44d75cb65ad25ac8c95f57528614573077e954ce01505494817d546b450553e31fd3532edde451eabfb35191496950d3c35450ae33c7506e7f2e502e92735014fdb04ff25d8b4fd121974f36a8fa4da364de4d09940e4caa10e14c7768a74b5bf3624b0f74944ace58f54a6988754a08bc23494c888f48f8b06447fb747d470ecbff462662154617139e45e89c56413b5f054058deb63ff40e363f42ac8c3eeadb903d1f024d3c6da0a33c62f9e53b388eb53adc66a7399bc383384fac783815205b37ba67653752c90a37397a4e365ed8e43654b14c35ad773a349424f7348c761633ec86d532acd744321432e1312b9b14303e70de302f8ce2
  | 7, 2 => 0x9560f3aa9480ddad935188d7934b6f3192ce85cf915af28d8ebfa1028db76d598d9cd6c78cca83998a3f56048a37eba78a25308789bd03a787659d5886e3004086b488f886a4ad49853d32d183aabd25832394b5826826e882168d29820356687ffebd7f7fe9b84c7f841ff87df175d97cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb67b00d6f17946e4da7923caef78f553a77620d9db7436c2fc73f775a67167d63b6fb56d036dfce96c6cee0d7a6ce020e06c7b909a6c512b576b6a5fa76b4aab856b0cda836acb8a7f6a6fe8176975341168cf3d366837ce9a68028e146779fa3d66e558d16631b1d664175001624070e5604338f960310612
  | 7, 3 => 0xcc0856b0cb6b1e10cb56f506cb0b42a6cae5c4f2c9c5acbcc6174aa0c5acfdc7c1d923f7c13068fdc0d914bec095c867bfd1519dbfbf85dbbeb3f465bdc60a32bdc0bc7ebd52b618bd4c0d55bc9aaea5b9e02942b98a0a69b8b5244fb7e37ecfb7009315b656a56fb6522288b623ab40b587319eb4931f91b37fd439b3515cf1b2d69316b001872daf9cb6adaeeb5503aee8949faecc753fae962dd4ac515e29aa0e7879a835d8cba8076183a7a8cba9a6c6be5fa50cf6aaa49e7f3aa3e855aea3ae2370a37fac28a145a79a9ffac4cb9dfb7ec59da04c4f9c21b0549a099c70994ca46b9929642998fa57c198e7d3eb98cbe07998c5d9dc96690573958f6af2
  | 7, 4 => 0xf8333900f7ce6880f7a8169ff7665bf7f75d2e2ff72122fdf71d06d6f5aa73b3f57e7fabf4e5db48f3adac55f365579cf34f8eabf2cc3d2cf2898410efb05c7bef72843ced329c60ed2fdec6ed1d4acbeccb0e46ec5e1b31ec38a7d3ec19ac9cea5d9077e7d665d6e69c076fe645f105e5543860e4de95fbe3be9f8ae35cd0e7e34654cee1e8a0f2e1ccd6d3dfe511e1df5e157adf139509dd60eb97dd229a27dcbcbfbbdc9e6a1edba82c2bdb51547ddab582fada8bdfaeda270f2ed9b7ad58d975ad84d8bda17ad70574bbd628af5ad5fa3812d42c471fd3975d0cd2ad1fe8d134b39dd08351f3cfd813ffcf99e309cf73437fcf0cd2a7cec1e1d5cc6d2730
  | 7, 5 => 0xff8aa1b4ff34a24cfe0a371cfd31b98dfc4d7feafbc9b57dfb2154dffaa79ad1fa8c0fccfa7a64eefa0b22b5
  | 8, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a54aeeb5503983672418151f4be7f3856a27bde9db26bca2ef067219c7049b826cb3f42ac8c3c6da0a33c08d0233b576e792c66de410bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f000000f0fcccc0000ccccaaaa0000aaaa00ff000000ffffff00000000ff000000ff00c0c00000c0c080a2000080a2
  | 0, 1 => 0xffff0000ff00ffcc000000003f3f00003f3fcccc00000000aaaa0000bbbba2a20000f3f300000000ffffc0c000003f3f
  | 0, 2 => 0xc0f30000c0f3f0f00000f0f0cccc00003333aaaa000000003c3c00003c3ccccc0000cc005555000000005d5d00000c0c
  | 0, 3 => 0xf0f00000c0c0aaaa0000afaf333300003333c3c30000c3c3cccc0000cfcfffcc0000ffccaaaa0000ffffff330000ff33
  | 0, 4 => 0xcccc0000c0c0ccdd00000000c0f30000c0c00033000000ffc0c30000c0c30f0f00000f0f555500005555aaaa0000aaff
  | 0, 5 => 0xc0c00000c0cc3c30000c0c00000000000ffaaaa0000bfbff0f00000f3f3a0a20000a0a2a2a20000a2a2f0f000000000
  | 0, 6 => 0x30300000303003300000000cccc0000ccc00f0f00003f3ff3f30000f3f3333300003f3faaaa00008080515100005151
  | 0, 7 => 0xfcfc0000fcfc303000003030fffc0000fff0aaaa0000a0a0fcfc0000f0f0ffc00000ffc0aaaa0000a8a8000000003333
  | 0, 8 => 0x333300003030aaaa0000fefe555500001111aaaa0000eeee000000000f0faaaa00008888f3f30000f0f0333300003232
  | 0, 9 => 0xffcc0000ff00fffc0000f0f00f0c00000f0cffff0000c0c0aaaa0000aa00aaaa0000fafa000000003f3ff0f30000f0f3
  | 0, 10 => 0xfcfc000000000f0f00000c0c1f1f00001f1faaaa0000aaa0ffff00003333333300000000cdcd0000cdcde2e20000e2e2
  | 0, 11 => 0xccccafae0000afaeaaaa0000eaea555500004444ffff0000ffc0f0c00000f0c0f3c00000f3c0cfcf0000cfcf
  | 0, 12 => 0x333300003330aaaa00000808cccd0000cccde0e00000e0e0ffcc0000ffc0f0f00000f0c0f1f10000f1f1003300000033
  | 0, 13 => 0x323200003232ffff0000f0f0000300000003cccc0000ccffffff0000ccccaaaa000000fff3f30000f3f0555500005050
  | 0, 14 => 0x555500005500aaaa00003333afaf0000afaf0f3f00000f3f555500005454aeae0000aeaefffc00000000aaaa0000aa88
  | 0, 15 => 0xf3f30000c0c000000000fcfcffff0000aaaa0e0e00000e0eaaaa0000ffeecfcf0000ccccf3f300000000aeae00000c0c
  | 1, 0 => 0xccc80000ccc8ffff0000fff0555500005544aeae00000000cccc0000cccfc8c80000c8c8333000003330555500000505
  | 1, 1 => 0xff330000ff00aaaa0000ff00555500004040ffff00003322aaaa00002222aaaa00002020ffff000030303f0c00003f0c
  | 1, 2 => 0xf0f00000e0e0c0c00000f0ff0f00000f0f3333300003300cccc0000cdcdfffc0000fffc88880000c8c8555500005550
  | 1, 3 => 0xbbbb0000bbbb332200003322fff00000fff0f0e00000f0e0ffff0000ffccfffc0000ff00aaaa0000a080f3f20000f3f2
  | 1, 4 => 0xf0f00000f0caaaa0000aa80ccdd0000ccddaaaa0000ababaaaa0000aabbc0c00000f3f3cccc0000fcfca0a00000e0e0
  | 1, 5 => 0xf0f10000f0f1fac80000fac8cccc0000c8c8ffcc0000c0c03f3f00000c0c373700003737aaaa00000f0f00000000ffcc
  | 1, 6 => 0xf0f000000000f0e00000f0ec0c000000000f0f00000f1f1333200003332030300000000ff000000ffccd1d10000d1d1
  | 1, 7 => 0xfafa0000fafaaaaa0000aaafaaaa0000fffa2e2e00002e2ecc880000cc88ff3300000000ffcc0000f0c0ffff00000c0c
  | 1, 8 => 0xffee0000ffee00000000f0f0ffea0000ffeafffc0000ffccff0f0000ff0fffff0000fcfceeee0000eeeeffaa0000ffaa
  | 1, 9 => 0xfffa0000fffaffff0000eeeeffff00000f0ffaea0000faeafefe0000fefef0f00000f000ff0f000000003f3f00000000
  | 1, 10 => 0xeeee0000e0e0eaea0000eaeaffc00000ff00000f0000000f050500000505ff000000ff330f0f00000f00ffff0000fafa
  | 1, 11 => 0xaabb0000aabbff0c0000ff0ccfcf00000000baba0000babaffff0000ffaaeeee0000eaeafafa0000faaa151500001515
  | 1, 12 => 0xf0f00000e0e0aaaa00000a0affff0000fffcffff0000c8c8000000000303111100001111ffff0000e0e0f0f00000f0ff
  | 1, 13 => 0xffff0000eaeaffff0000ffee00000000c0c0000000000055ffc80000ffc800000000000fccc00000ccc0010100000101
  | 1, 14 => 0xeeea0000eeeaffff0000f0a0f0f00000fcfcffff0000fefeeeee0000eeaa000000000505ff000000ff0ff0a00000f0a0
  | 1, 15 => 0xfcfc0000ccccffaa0000f0a00000000011110000000000330055000000550f0a00000f0afafa0000eaeafffe0000fffe
  | 2, 0 => 0xfafa0000fa00ff110000ff11ffff0000050500000000fff0ff300000ff30ffff0000f0c0fafa0000c8c8f0f50000f0f5
  | 2, 1 => 0xffff0000fffaffff00000033ffff0000ccc0ffff0000cc88ffaa0000cc88000500000005ff0f0000ff00ff050000ff05
  | 2, 2 => 0xeeee0000ee00001100000011ffff00000055fff00000ff00fff000000000ff000000fff0ffff00001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10283a094018700a044010700a0940101c360540786802194018602e054010582a0b401808281340104802114018080c104078380a0d401030020b401018140940101810054038180a0440180802004
  | 4, 0, 1 => 0x104802194010a04e1e40101c0a1d40109802054018084a0540b0540a044018040a2440180846054010540a22401808382140d05824194018080c0a4010540205401030022040107c180b40101c0c1e4
  | 4, 0, 2 => 0x101c4e0540d058241140180842134018141a244018085c054070040a2d401030022c40101426094010ac2a0540180838144018045204401808022a4078680211401808141d401004520940107c2a054
  | 5, 0, 0 => 0x10040a3704a80c34021083540602158180aa030d008021950180802051b280c041f10875404161a81412a020301468095018080c1417a80c041610075404330301412a020b0146409501818222202280c04011887540602030c044a03010843a2f5
  | 5, 0, 1 => 0x18040a3702283c341603045406020302c44a031e80802055018084e3c11280c76010281141e3a060040aa03010841a1d503004320404a80c04010c87540602030e444a0f07058020550107c18051c280c660602811404160304832a030b01464045
  | 5, 0, 2 => 0x18080c3106a80c04060c8bd404160311412a030b0185204501808240110a80c2c0622011404281381486a02198843a095018082e0102a80c34020090940602030501aa03011040a3e5018082c0520280c043f0084540602198847ca030300478045
  | 5, 0, 3 => 0x1018024a04a8081801029254061a0b04828a031981828045010580c0b04a83c041608875406020b06c0aa03010ac0c145010ac18051c280c82050e81140602240180aa03010040a475010580c4604a80c66210e811404330305012a0301004841d5
  | 5, 0, 4 => 0xc040114a00866060c82540602288040aa03011400c0550000c9e0102a00c0427108894064e010040aa021f8040a095018580c0b02280c04050e93540616138f008a030b0187204526038040102a83c061a0092d40602030641aa0301018842f5
  | 5, 0, 5 => 0x7808ae0102a80c04161a8f1406020305c0aa0f018680a0d5018080c4206a94c04160887540c141101012a0203014ac0950180866061e280c04161e0c940602208040aa0203014aa095018082c352a294c2c0529011406021980442a030d13c02055
  | 5, 0, 6 => 0x18080c3017a80c0416030b1406020b018bca00018080a13401808560621280c041603079404060097412a030105836145018180a5602280c04162e0754b602060040aa0301168421d501808b2050ea80c0458108bd406022401828a0e0b0180a2d5
  | 5, 0, 7 => 0x140180a0421a80c043303085406020b08464a031f804280450198c040102a80c2c050e891406023101842a03030f044045018080a0d29280c0461030154060202834c0a030b09c4204503064440404a80c04190e889404160c874bea021f80428095
  | 5, 0, 8 => 0x10fc021904a80866061482540602008846ea03011a40a1d5018080a4711280c04162a0754060203004d0a03010586a215018080c211a28040a1d02025406020b014cea0301018cc22501808b4060ca80c04420e889406020b1940aa02320143a095
  | 5, 0, 9 => 0x18cc0c2902280c0401029b5406020300440a0301004961d501808d80102a8180a2f02025404062508812a6b010ac18055018083e0605a80c043f008f140602198443aa18010040a0950193c040506a80c0416031a9406640287408a030107c0c395
  | 5, 0, 10 => 0x18082c273429302c0c02811406020b018e6a020b0148e095018080c4b17a9b804070301543e060281012a02031c844095019c4040102a80c7a4f008154dc03010a43aa03011880c70501808020537a80c2c190e8114dc281381408a03011680c425
  | 5, 0, 11 => 0x180856050ea8082c51028254041b0288812a0301018960d5018082c063b280c0416289d542c062501012a03010503a2f5010cc0a1d04a80c2c0523811406020a0345ea03010ac0c0b501818e42202280c04060a1d140c050681012a030b1083a045
  | 5, 0, 12 => 0x180866141f280c047900815406161487408a0301018f0225018682c1225a80c041406875406020b814c0a0301058ee1d501858a2050228082c290e8254060203084aca030d008280d501058881d04a80c041f0a075406330287408a0f0101802115
  | 5, 0, 13 => 0x10183c2204a80c0406330bd406020308044a030112c3a225018cc281d02280c04050e9f14060203004b8a020b02c3a0950d008022104a8082c063d825406020b1c03aa03011e80a2f50180824010a280866140e82540602031a044a050e88808095
  | 5, 0, 14 => 0x1818020512280c04331e07540406108bc12a020b018327e501868041702a80c02210e811404330c87412a03011400a1d50101802192fa83cfa1a0081541e0e0b0143aa030107c841d50198c9e0102a80c040537889406020b0f08ea02008843a095
  | 5, 0, 15 => 0x10a0360521a80c04010289140606008c408a020b014de09501818422f02280c9e3a00815404820288812a02031c85e09501860040110a80c043302a05406021980428a030b018d0045018080c8011280c2c2702811406023f8040aa030109c28225
  | 5, 1, 0 => 0x18082c2123a8087e0506825404160303016a030101908225018580a6f02283c0406088894061f0308408a53010580c19501018420d04a80c041641815406020b0783aa03410144404501818e42f02280c045a0a075406022c0505ea030101802545
  | 5, 1, 1 => 0x18180242022800040703015006023f8180aa164101408095018082c0622a80c044102875406023101828a03010cc421d507868020504a80c2c270a011406020b01860a03010580c85501818420d02280c0c010c81140003278141a8020b01900095
  | 5, 1, 2 => 0x180802141ba80850060f10d404060293412a03010580c0b5018300a0d02280c04062e08940602031e05ea03010586a145018080c141a28082c870282550c021409c0aa0f010580c445010cc521d04a80c041613951406021981828a030105828325
  | 5, 1, 3 => 0x18040a5202280c043303065406020b0191aa02030048809501868040108aa30041603015406210e88808a030b019160450101832222fa80c041645075404010298012a89010580a525010843a2204a80c040602a21406331487408a6e010a00a475
  | 5, 1, 4 => 0x49008020504a8082c0c058e1404162524412a6b060040a04501808c40621280850060292540401028bc12a03010580c905018080c052b280c0401088754045a0308412a034780802055018180a2212283c0416032394060203004eea020b01824115
  | 5, 1, 5 => 0x18080a1d4b280c049503015406060c88808a0301048024b50b01832042fa94c04160302d406020d8040aa161087408095018080c0138280c0406210d140602030445ea53010580a945018082c9302a80c04062a089406160317008a03010cc0c425
  | 5, 1, 6 => 0x1808820523a8081801028b5406010287408a03011680c9950181884220229f43416090154c8060281012a03012600c055018080c8417a80c0406088354060203050aca0f0701802055010040a1d04a80c041618875406021f80462a03010180a975
  | 5, 1, 7 => 0x18087e01212800060102891006020300458a024e0180a0950780c340110aa6c040c0081540602030043ca1a0100428095018180a2f02280c0433030c1406021f8841aa03010fc021950193c02051228080c05178254069a010040aa0f0d0580c195
  | 5, 1, 8 => 0x18080ca202a9ac180511011406010a07408a030107c0c5c5018080c422b2809420102825404062228012a03010443a225018082c0523a80c04063b889406020b27d3ca0f01058321d501018882204a80d3a4f00815404060283412a02008503a095
  | 5, 1, 9 => 0x1004321d04a80c0c1417811406020b01946a0301018e0225358082c0c05a80c3402008f14060200884c0a1a0b0480a095198180a0404a80c3002008514042b0301412a1a0100432095018080c2126aa6c1c0200815404060a0bc12a020b0300a495
  | 5, 1, 10 => 0xb018880404a80c2c06390114061f0305008a03010cc0c4b501018280d04a80c04a50081540602008f03aa03010580ca45018ac0c0502280c04620312d406020b1440aa030106c0a225298082c190ea8082c0639025406020b09c3ca03011680c115
  | 5, 1, 11 => 0x18082c450ea8082c062e825404480301412a0349008022153580818052b280c0c140681140602030f05ea020b01c0c05501858221d02280c04161807541e0e0301444a020287444095018082c3525a80c0401108bd406020b0508ea02030645e095
  | 5, 1, 12 => 0x1858360502280c0416031ed40602030154ea020b01818205018082c390ea8080c1906825406021f80472a030d0080a8850000c041c02a0080e060290d40602030054ca0203014f80950180866140ea8082c1b02825406023f8143aa4c060040a045
  | 5, 1, 13 => 0x103002051c28fc020502025406164587408a030c0040a605010503a2204a80c0416031e1406570081408a03010580ca95018080c5e11281802210202540602008843aa03010183c225010580c1954280c0c053e01140602030f01aa0301058161d5
  | 5, 1, 14 => 0x11680c1404a80c04160308141e1a060040aa03010fc024b5018580aaa02280d580200815406140e88808a03010143a565018080c2117a80c040602aad41e0300814c0a03010cc321d5010580aaa04a80c3e0621011518020b0143aa020b0182a055
  | 5, 1, 15 => 0x18095e0602a83c064f00815406021e07444a030b0183c045018080c2106a808c2060282540602198148ea03012b8020550180802054f2808321d110254dc023c8143aa030b2b40a0450180866420ea80c04062f1354061a01004e0a020b0183c095
  | 5, 2, 0 => 0x10141a2f04a80c045a030f1406021581842a03012600a1d5010180a7404a9f40412008154045a0306412a0301058363c53587c180502280cc20602811404280287486a021981842095018082c0640283c340e0081542c140e81012a000783802054
  | 5, 2, 1 => 0x18143a2f02280c2c0102891404160a81470a030b0f03a04501868020516a80c04331807542c190e81012a02028745e095588082c060ca80c4e010281140602580180aa03208180a045018083e0638280c341609085406330308408a0f0101802195
  | 5, 2, 2 => 0x18082c0559a80c04160d8854a6020b01822a030f8143a045010141a1d04a80c0448030854040c0288870a03070080a0d507808180506a80c040102949406020081564a020b018222d503084440404a868040506825406021f8501aa020f8143a095
  | 5, 2, 3 => 0x4d8083e0c02a80856050e8254043f0088412a03198147c0450180890061528082c4a0e82540602031c8f8a03010180ab65018180211022808240102825406050687408a02032d40a495018080c3111280c04b40301540433028f812a0f0186802145
  | 5, 2, 4 => 0x1808660537a8097601028254dc021406c0aa03010cc961d50b0300a041c280d740200815406020300416a035c8080205501808021430280c7e0110811406020300472a6b07008020555c0080c055ba80c040102a5140602030509aa330287408095
  | 5, 2, 5 => 0x7838b40602a80c2c12029814045a0287412a022c0145e09501a4804010a280c043303045406330081408a03138144404501808d20602a80c04010a0bd40602030051aa0f0101832225010cc020504a80c2c0618811406022d018e0a021381444095
  | 5, 2, 6 => 0x18082c1b0f28180214020254dc02140183ca0301004281d501868040118a80c04163407542c270281012a03010841a2f5018080c213a29ac04160a815400020b0540a803010580cbe5370a00a1d0228082c065e825406020301578a03010584e395
  | 5, 2, 7 => 0x602240040aa02310180a095
  | 6, 0, 0 => 0x18082c06008658069d0103002056018087e16030e5806025f858a2056018e804060085180003010580c4a50000c04060a0bd406020b3044e05600008660602825406022c0182822601b000416438158a603010580c14601808900602981806025f8cc0a1d6018082c1f030858063f0301444046
  | 6, 0, 1 => 0x82c062202540003010580c725618080c0511025800030107c0c1450180866790287581e7d010180a226018082c05290f9800030d058240550000c6606028114d603010ac0c056010cc0c050e825806022d0180a6064d80c0416030519846e010a00c056018082c061083580003010ac0c055
  | 6, 0, 2 => 0x1018020504b1980416030300a3861f8580c05020258000301058221d5018602c06029818069d01058281d65c00c04160301580633030143a0460195c2c0602811898020b0180a0960000c0416031dd406c5010580c05601b100416030158060606014440463580c041f03051806021f81802216
  | 6, 0, 3 => 0x3700c0416108758061a010143a2264300c04161a81580616140143a046000180a220202540003010143a22501a3c041602875898030b0180a04600130040c0081541e03011880c0560780c2c06029818006b0b0300a045018580a1d2901181e030d058020560000c04060a035406020b01802426
  | 6, 0, 4 => 0x18082c060293580003010180a7c50780c04161a8158dc1a010a00c0560000c04160d8154061a010580c7060186804480301581e1a0b018180560000c044803015406021f8580c4b60780c04330301580602030141ac86018080c051110d80692011680c05601b1c0416028758d603010143a226
  | 6, 0, 5 => 0x1809985a0301580602659900c056018082c0102949800030115c02055018082c01029818d603011680c0564d80c041603109800020300442095370080c01028258dc03013280c05601b240406028898061603014085f6018082c210e88980602570580c056018082c0602a79800030101896225
  | 6, 0, 6 => 0x78681c1603015800000193c02054078080c0511025834020b0143a0963700c046403015800030107c0c42501a74040610889806021f858281d66700c04640301599a03010580c2163700c042702889800020b0143a095018082c06028e1800021f8040a095018097e16138158000301059161d5
  | 6, 0, 7 => 0x3e8082c060901580003010503a225010180205110259a003010580a1d62600c340200815806cf010180a2263e80c34020081593603011880c0560183804160287581e020b0300a1d6010580c050490d8000303004420453700c0c01028118d6030107c0c42601b000401028758d6020b0143a096
  | 6, 0, 8 => 0x18097e16029bd806020b01842d4601b000406028bd806020b1440ad36018580c050210d89803010040a1d6018097e8202889874020b0180a09601b480416030158fa03010040a1d63580c2c050e811806020301444d160000c041602aa9400031f8040a045010580c2702825806020b1680c216
  | 6, 0, 9 => 0x3e80c0406028bd806c00107c0c05601868045a0305180003010580c1e54300c04160287580003011680c145018082c060c88993a020b01842096370082c2702825806cf010590e056018082cd602875806021fb58020560000c041656815400036a81802055018580c27028118064f0105802056
  | 6, 0, 10 => 0x1b0004060283581e03010fc020563700c2c2702811806021f81842226000082c140e825406c0012700c05601059940602825806020b01828386018080c0102b4d99e020b0180a096018082cd7030159366b01058180560780c0406008858061a0b0180a2d60000c1801028114069d010cc0a1d6
  | 6, 0, 11 => 0xb018020502025806020b3684e056018082c0621089804060288812c66298082c06028e1800cd010180ab754300c04160312d806026c8580c05601058c8060282580602030040ad862600c041f03015804bf0b2080a096018082c5803085806020b0503a3e6001ac041f0601540003011840c055
  | 6, 0, 12 => 0x18082c050e8b5800030109c0205501868040102825804164f8143a09601afc2c820281189803010180a0d60780c3416030518fa03010180a0d60000c0433030854dc03010cc0c05601809ba06028898dc03010580a3266100c041603015806020b3700a1d66d80c040600815800030b0503a045
  | 6, 0, 13 => 0x18097e1643815800020b0643a095018082c060092d806de010180a2264480c0416028758dc0301018023c6018086606108758061a01304020560000c0405068bd40416030480a096018680406029d18d60301059040560186804164101580003010180a7453700c04161a81580606028896e046
  | 6, 0, 14 => 0x18082c06258b589803010580c216018e804010287580003010143a2f5018098201028758000301058781d50186004160a0759c203010580c05601b0c040610889804c1320180a09601809c01603015806164f8143a046018082c066f8158043f0b018420960180882060287580602008143a096
  | 6, 0, 15 => 0x18082c050eadd800030107c0a1d5018082c06210e180602030145e096018082c06138f1806c1320180a04601ae4041603015806020b01828606018fc2c061081181e0301058281d60186804160085193603010580a1d6018082c061e10d800020308444095370080c0511025806020b0180a946
  | 6, 1, 0 => 0x4d80c04160312d8069d010584e0560180998160301581e53010580a1d6010580cbb0282598403010580c1463580c041f02875800030308444045018098206028bd8dc0303014440460b0180a0404b19800030d0080a0d5018082c050ea05806c0010143a226018082c010a07580416140180a2d6
  | 6, 1, 1 => 0x180938c1030158a60301058281d6010580c750282580602030141a096010580c440497d80602308180ae26018082c0605815806020b018282f60000c0433028f9406020fb040c0563700c0416138f18fa03010143a226010cc2c060282580003010180211501a7404060085180003010141a1d5
  | 6, 1, 2 => 0x600082c050e82580003010fc022156700c041602875806020b07c0c1463700c043f00815806020b0180aa8601b1c04060081580692010580c14601809820602835806330b0180a0460180996160287580602658fc020560000c0412008154dc0301018022160000866050e82540602158580c056
  | 6, 1, 3 => 0x358082c0c028e1806020300442226018082c060a0359c80301059040560186804bf00815800020b0300a385018082c061090d806020b0180ae360000c66050e8114d60301058421d63e80c045a0301581e03010184222601868041610875800160308408095370580c05020258dc03010580a1d6
  | 6, 1, 4 => 0xc04067308940003012ec02055358080c010282583402030040a0966100c041603109806021f81802146000080c01028255b603010180a226010180205068258069d010580c1160b0180a2202025806025f8040a1d6018e80416030859ca03010580c056018082c06138859c203011900c056
  | 6, 1, 5 => 0x18097e06028bd806020b0180a7c63700c04061e089806020b018ead363580c04640301580003010cc020550186804640301580406008143a0963700c0416138859a0030101802056018080c0511159800030109c0a225018089016030158060e0101802056078080c0c008158fa030b0143a046
  | 6, 1, 6 => 0x181802050e81180602608143a22601868041603065806020b018163867200c041603015804160300442096018082cca030858dc0301058281d6001b804280287540602198180a526018080a1d110258041602874125f6018082c06258898041603015a60963580c0c010281181e03010cc0a1d6
  | 6, 1, 7 => 0x18580c011081190c030101802056018082c060c87580003278580205501868045a028758069d010590e056018082c1f0310980003011680a1d5018580c056981180003011600a2f5018082c050ea79806025f87c0c056010fc2c0102825806020b06c0a4363700850060290d80416030146e096
  | 6, 1, 8 => 0x611ac041606015806022d3040c0560003c0416030654061a010580c426018087e1603045800020300428095018098206029f1806025f8180a0d6018082c140e889800020b09c0a09501808b4060282580616030146e046018082c050e8e18063d010580c05601b780406028bd8063b0b0180a046
  | 6, 1, 9 => 0xc04620301541e030d0580a1d601ac404160301580416608143a0960000c0c010a011406020b018841d6018082c0602ba980416033a40a0960000c2c2702811406020b0180ae860000c0406088894069d01018282266680c04160305199c030139c0c0566800c041613815806020b01824216
  | 6, 1, 10 => 0x185982050e81180406028885e0960000c043303015406c7010180a2260000c0416028c940616060040a046018080c01028b58dc030101842226018580a1d02025806020b1680c146018082c060291d8d603011880c05601868046203015804160312812c663700c2c061e011898030109c02056
  | 6, 1, 11 => 0x18080c720288980602308580c0563580c0406028d181e030d0580c4b66100c0416030e580003010ec020550000c04161a81541e031d0580c056018082c0602bb190c03010584e056000080c010c82540003010180a34501bac041641015806020b01828d463580c0433030158061a010cc0c056
  | 6, 1, 12 => 0x7780c04060081581e030101802146018082c510301580003010580c4454d80c04060081581e03010584e056010fc2c060282593a020b01828096018180a22178118dc03010580a476018082c060f10d80602320180ae260000c0406008f15dc03010580c0560000c0401028dd404060081412ed6
  | 6, 1, 13 => 0x18082c580305198e020b0180a0960000c2c06088114d6020301444096018080c0102add98403010580a1d60d0080c051102598403010fc02056018087e060a0898000203014440952600c041603015806025f8143a2263586804160601581e1a0b0a00c056018086616030858061a278580c056
  | 6, 1, 14 => 0x3700c2c0610811806f1010580c05601bac04160301581e03010580c206010180a1d110258069d010040a1d60780c0416258759a003010180a2263700c04f0030158060230b040c0560000c044102875406c701059760560183804060288981e02030300a2260000c0433108754dc03010cc0a1d6
  | 6, 1, 15 => 0x1a740416030f180003010584e3c501a48043f00815806060287444046618082c060282581e020b0a00a1d60193c041602875806020b3cc0c056010580c211102593a020b01832096018097e5a03015806020b0180af26018082c06029258069d010580c5463580c0c051101180003010cc0c145
  | 6, 2, 0 => 0x1b0c04060a0898061603084440466700c04060081590c03010180a226010fc2c060a025806020b018402d63580c04160302d9e803010580c056018082c050ea51806026b0180a22601809960600815804bf0b0143a09601a740406028bd8060219818281d60000c04160302d40692010580a1d6
  | 6, 2, 1 => 0x1afc2c050e8118000203050440950198c0416030159ec03010580c0562600c0416030518004c010a00c0553e8082c06028b58d603010180221601b0004bb00815804f50b0180a0960186804060088580053010580a525010580c051f0258060203004420d63700c04060081598002030040a096
  | 6, 2, 2 => 0x18082c060290d89803010580c31601b140406008158d6160301408096018080c01108758d603010580a1d63580c043f0081581e020b0180a5f6018fc2c060a0118061a010fc02056018082c0600845806025f8580aaa60000c041602875406020b3dc0c05601ae804160287580003010fc02055
  | 6, 2, 3 => 0x1059ac060282599a02030144409601059e00602825806c70d008020563580c04060295982c060287408096010cc2c050e825806025f8595a0560000c0c14110114b603010580c0560000c0406029595a0030b0180a0460000c040602955406cf01059040563e94c04160301589802030040a096
  | 6, 2, 4 => 0x18082c6c030158000203064440950101802050497d806027c87c0c056018087e16030f1806330b0143a0460c0082c06028258061a0103002056018080c05110b590c020b0180a096018087e1600885806f8010580c0562600c0c01028118043f0b01832096018082c06108dd8fa03030040a046
  | 6, 2, 5 => 0x580c14020254001a010040a095010580c010282580003010fc02145018f49e16030158041603014127e6018082c06029bd800030101878225018080c05113e98dc0301018021463700c0416031a180003010584e2153700c041613815806020b0180a6d601859ac0602811806020b018961d6
  | 6, 2, 6 => 0x18082c06100158060203004282260000802050e82540602030040a386018681c0200815806020b018284360000c1c020081540002140180a4350003c040c00815536030105824056018082c0602b45806020b019d22163580c04160a07581e0301018282260186804160a07593603010180a226
  | 6, 2, 7 => 0x80c0517825406020b0180afc6013040c010282580003008143a045011600c0511025806c7012700c056298082c060282580416032080a0960000c0464028754069d010143a226018e80416030518060203084442f601b00043303015806020b0143afb6018082c061385180602031c80a2f6
  | 6, 2, 8 => 0x18580c82028118d6030139c0c05601818020502025806020b0180afd64d8082c06028258001603064080953700c0416138518000301058321d5001b80428138154061a01358020563e80c043303015800030139c0c0550000c0433030a540602198143a5260780c34060081587402030040a096
  | 6, 2, 9 => 0x358083e06028258dc03010180a226600080c0511025804160300428096018082cca0305199c03010180a226000083e060282540003030145e04501809ac0102875806020b0143ad4601b040c0102811806fe010580c0560000c2c061e01140602658180a2260000c3002008154a6030b0180a046
  | 6, 2, 10 => 0x3580c041621075806160300428046018580c055b81180602030843a2260000c3e06028114000301018e4225000080c05068254000301058841d5018082c060888980602800580c0564e8082c050e8258004c01058180554300c0416031518d603010184222601bfc2c06028118061a0101842226
  | 6, 2, 11 => 0x3e80c0c0511011806020b018241460132c2c0602825806c3010580c2166100c04060081580003030141a0450180a021603015806de010580c0565c00c04060288980003010580a475018080c010294990c03010580c3c6018080c01029818d6030f8180a046018082c064fb8981e03010040a1d6
  | 6, 2, 12 => 0x3700c04060a089806026b0180a0d68100c045a03015806cb0b0180a046010180a220497d8d603010cc0a1d6018082c06108f9806020b018023c60186804330287580003010cc0a1d50d0082c061082581e0301018024b60780c0406028bd804160300432096018082c050e91d800020b01894095
  | 6, 2, 13 => 0x10580c05110258043f0b0143a096012fc0c01028258d6030b0184204601a48040600815806020b2080ad36018080c05111358064f01018020564d80c34020081581e030107c0c0560180866060282599c030b0180a046010580c210e82580003013fc020550000c041628815406c0010fc02056
  | 6, 2, 14 => 0x18080c05110e180602208580a1d62600c04160287589803010fc02056018580c210e81180703010580a1d60180866161087581e03010180a0d63e80c043f008158000301058521d501b1c045a0301580003278580a1d5018082cda0301581e7d0d0580c0562600c0406008858060219b040c056
  | 6, 2, 15 => 0xc04330a075404c103014440960000c0a1d11011406c0010580c9f601a7404164101580618010580c2163580c04060081580602198580c146010180a220490d90c03010580c2160000c04060081558403010584e056018fc2c050e811806bf030040a0466680c040610889800020287444095
  | 6, 3, 0 => 0x1838045a0301580616060143a0460000c3402008854dc030b018280463700c3402008158006e140180a0454d80c041f03015834022d0180a096018180a220202582c0602810125f600008b4060282541e030d05824056079f4041602875806020b0180a246018080c055b8bd81e030d0180a226
  | 6, 3, 1 => 0x18580c1411011806020b0180a566000580a1d0202540003010584e055018580c05020e1a0a03010580c056010580a1d1f025806020b018422d60000c0401108754dc03010040a1d6010580c141102581e03010580c776010580c05048e1804160301413046018082c0602b61806c10301444046
  | 6, 3, 2 => 0x3e94c04160287580616028747c046018082c050e90d8d6030101802146078682c06028258060203014a42260186804060085180602030144460601808b006108898d603010584e0562980c0416030858061a010584e0560780c04050e8898060203004280d60000c0416031a150c6e010a00c056
  | 6, 3, 3 => 0xc04160308140602030040afb60000c0416258754063a010580a1d6018080c0102b2182cc10301408096018087ec10081593603010580c216018080c010a075806025f8cc0c0566100c040602889800030101802315018e80406008858000301018422f53700c0406028bd806021f8040a096
  | 6, 3, 4 => 0x18080c0102b89806020b018283765c00c0406028bd8d6030107c0c216018082c061e089830020b0143a0960000c0416029bd40602608180a5566800c041656815800030107c0c2153700c041f0301599c030107c0c0560780c04062588980003012080a225010580c19110258000301018e42f5
  | 6, 3, 5 => 0x183804160081580416140180a43601a4804060288981e020b03002056018082c050e9bd8041603014c00960000c0406108354dc03010180a0d60000c0406008654064f010180a226078082c050e825834020b0040a09601a7404161087580602199e40c056018087e1600851806027c8580c056
  | 6, 3, 6 => 0x4d80c0416031c193a02030040a09601afc0c0511011806020287444b76000082c82028254061603014a40460186804160304580706010580c056610082c060282580003010584e1458100c04160301580416008143a0960000c043f028354063a010300205601b3c041602875804bf0301444096
  | 6, 3, 7 => 0x6800c041641015806020b3280c4b63580c04160901580416030145e09601c20041603015806c0010cc0a1d60003c061a008154d60301018024266100c2c06028118d603010180a226018082c0674851806020b018221d60180a0e160301580616008143a0460000c04060090940003010180a225
  | 6, 3, 8 => 0x18087e16108758069d010580c19601018ea0511025804160f8180a096018580c05178118fa03010cc0a1d60000c0433148754060203050442f6018082c0639015924020b0180a0960003c04160304540003010300a0d50000c2c820281153603011680c056298082c050e8258d616030300a046
  | 6, 3, 9 => 0x780c74060081580003010843a225010580c05068258dc03010143a226010580a1d04b1997e16030140809601868040602935806020f8180a386018087ebf0081580003010180a4d5018082c0602c29806020b06c0c056018098264028758a6030b0143a04601c2404060288980003010590e055
  | 6, 3, 10 => 0x3580c04060a0898dc0301058360560780c0416410158061a0101828226010580c050e8258043f030040a09601a740416031098d60301059760560186804010298180003010040a5258600c04160301580003010040a60501809cec1030158070b010580c056018082c060912d8004c010196a055
  | 6, 3, 11 => 0xc0401028bd4d603010580c5c6018080c05113ed80416030300a2d60000c04160317161a03010580c05601868045a030858063f030040a046018080c140e88980003011680c2153700c045a0301589803010180205601808f216028758006b01030020550180802050e949800032781802055
  | 6, 3, 12 => 0xd2402008154060203014447c601b1c046403015a2003010580c05601a74043303015806c3010580c1460000c9e0200815406021f8580c196000082c210e825406020b01842386370082c050e825a1e03010580c056018085606028e18064f0b0180a2468700c041603015804160301412a86
  | 6, 3, 13 => 0x18082c060a0f9936020b018180560000c2c210e8114dc030b0143a0460d0082c060a02580602198143a09601b0004161381580003010183222501a7404161a81581e7d0101802056000082c060c97d58403010580c3c6018080c057108980602030040a49601a48340200815806020b0843a3e6
  | 6, 3, 14 => 0x10580c057d8258d6030d00802056888082c06028258dc03010595a056668082c060290d8d69d0105818056018082c066e0158069d278580c0566100c041f0301580416030503a096018087e1603109800030b0180a2450180866c1028758041602874440960780c34160308580606060040a046
  | 6, 3, 15 => 0x18680401028758d60301018842263700c0416030798000600814080950000c040102875406023d0180a226010594206028258061602874440460000c040621089404160327c0a09600008c806028254980301018021464e8080c051102599a020b0180a0962600c0416138158d6030b01828046
  | 6, 4, 0 => 0xcc80602811404162d0180a0964d838041603015806c0010593e1d64480c04160301599a030101828226018080c010290d8980301018023160780c0412008158041603015c409601860041610875806020b0183c05601c480416028758d603010040a1d6018580c140e8118060219858281d6
  | 6, 4, 1 => 0x13580c01028258061a010580c3c6010580c056a025806020b0143ad36018082c0610981807130d0580c05601860041603051806cf013c00c056010580c0504bb5806020b0180afa60780c0416108758061a0105802216018580c9f0281190c03010580c1462d80c040600815834020b01832096
  | 6, 4, 2 => 0x18082c061e075804160287412386018082c0602c558060265859040567780c04160301598403010580c2160000c2c060c811406020b004421d63580c0406028bd90c03013280c056010580c190e8258061a010180a2f6018580c05710118000301018024b50000c0406028bd62803010580c056
  | 6, 4, 3 => 0x10fc0c051102580003012700c0550198c04161381581e030d1680c0560794c0416030158d6030107c0c056078080c01028258061a0107c0c0560000c3402008514069d0101802216018082ca5030158dc030109c020566d80c041602875800030107c0c05501b580c01028118dc030105904056
  | 6, 4, 4 => 0x18680406028358060202874a4226588082c0602825804162c0180a0960780c04640301580713010580a1d60000c2c062101140003278180a2252980c041610875806020b018282d60000c0406028354000301004281d5018082c06008c5806cf010180205601868049c03015806020b018422f6
  | 6, 4, 5 => 0x1a4804160308589803010180a226018082d16030158d6030b018840463700c04161e075806020b09c0a4363580c0406028358006b010300a225
  | 7, 0, 0 => 0xc043f0b0143ac00018097e0600815806cf4e8082c0602b80006020b018421d63700c0416030143ae003580c0416030858dc6b018082c0602b800061a010580c216671ac06020b0180ae6e01868041603015c006e018082c0602b00180020b0180a0960033806020b0180ac00018099616030158069d01059820602b80d3a020b0180a097
  | 7, 0, 1 => 0x1b1c0416608180ae0001809820602889800030105818050eb000dc03010580c14600000dc02140180aa00018080c0511025800020b0180a092fb00c04bf0b0180ad37018087e16608180ae000000c04050e889406021f8580c0504b80d80020b3c00c057001f406160301408c6b018082c0602889c061a010580c0511380006020b0180a226
  | 7, 0, 2 => 0xc2cc10301408c00018580c05020258000f018682c0602b0000416608180a0960000006160287408a4c018082c0600815cfa03010580c0102b80006020b0143a3e63580c04160301470e00018082c060a08980000010580a1d04a80006020b0180a38601a7404bf0b0180ae03600082c0600815c00030d008b40602b0000003011680c055
  | 7, 0, 3 => 0x18082c060081412e000000c04164101541e0301059820602b800d6020b01818056018082c0602874a4ec23580c041603015c00c2018082c0602b00c34020b0a00c0570000c0416008143ac00018097e06028898061a010580c0530380006020b0180a6060003c06020b0143ac0001868041600815806021fafc2c0602b8000618010580a1d6
  | 7, 0, 4 => 0x3580c04160f8180ae0f018082cca03015c06c0010580c051138000602031d40a2260000c04160f8180ac0349068041603015c00025f8580c0504b0000692010580c0560003c0416140180ac000193c04160301580053018082c050eb00006020b0180a2f6018082cc1030040ae6e01b00041603015c00034e8080c0102b0001e03010580c4b6
  | 7, 0, 5 => 0x3700c04160301486e00018080c0c0081581e03012fc2c0602b800000301058421d5001b806020b0143ac0f018082c0609015cd603010580c050eb80c34020b0180a1d70000c0416030143ac00018087e06008158d6030d0082c0602b800d603010580c0563e80c04160301444e00018082c0602835800035f8580c0502334006025f8580c057
  | 7, 0, 6 => 0x18097e16032080ae0001a74040602889800cd018082c0602b00c041603014440970000c041603015f6c00018082c060a0758000001018020504a80d3a021f8580c0570000c04160287444c6e018082cc103015d9c0301059820602b800d603010580c1460000c34020b01828c6e018082c0613815c060265859820602b80c04bf0b01802057
  | 7, 0, 7 => 0xc043f0301444c000780c0406008158006b018082c062130013a020b0180a0960000c04d6030040ac00018082c0602b518069d010580c0c02b80c34020b1680c0570000006020b01832a00018082c5a0301580003010580c0571300c0416608180a2270000006060081408a00018082c064f8158006e01058500602b0000003011900c055
  | 7, 0, 8 => 0xd6020b0300aa00018082c050e949806c0010580c050eb8000003278580c0550000d86020301444c00010fc2c0602825806025f8580c051139ac06c0010580c0570000c0433030143acdb0780c041603015c0003010181805113218069d010580c057000000602198180aa6e018097e1603015c000301058b00602b00c04cb5f8580c057
  | 7, 0, 9 => 0x6020b0143aa000000c043f00815406c0010580c057db83c06021f8580c0570000006020300442a003700c040600815800030b018180502300006020b0180a5f60003cfa020b0180ac000000c0c05110114fa03010580c050eb800063f0b0180a0460000c0416140143ac00000080c05110254fa030d0082c0602b8009803010580c056
  | 7, 0, 10 => 0x3700d3a020b0180ae003700c041613815806020b3040c050eb80000030103002055018082c060287412e6b018082cc103015c00031d0082c0602b00c34020b3040c0570000c04160309c0ac030d0082c0602825c000301018020511300006020b0180a436001ac06020b0143ac000780c040602889800030d0082c050eb00000160301408095
  | 7, 0, 11 => 0x3700c043f0b0180ae0301059ac0600815c0602658fc2c0602b80006020b018240564303c06020b0180ae00018082c9f02875800030b018020502300006020301444b760000c0416320180ac00018097e164101580000018082c140ea8000416030040a0960000c0416650180ac0001b3c0416030158000f010580c0504b000069d010580c216
  | 7, 0, 12 => 0x4160308412a00370082c060282580003010cc2c0602b000060214018020560000c0416032ec0ac0f018082c06028b5c06025f8580c050eb83c06020b018020573580c04bf0b0180ae0301059820602b89c0000018080c2111280c34025f8580c057001b806020301444c00010580c0504b198000301304c80602b00006021f8580c216
  | 7, 0, 13 => 0xc0406008143ac003580c040600815800030d0080c0102b00000030101802055431b806020b0180ae00018080c0102835800030b0180a22023000fa03010580a1d6000082c060288812c000000c2c06108114006e018580c0502300006c0010580a1d6681b806020b0180ae9b0780c041603015c00000180866050ea80006020b018ea056
  | 7, 0, 14 => 0x3580d3a020b0180aec2018087e1603015c0000018080c010a28000003010584e0550780c04160301444e006d80c04160301580003010fc2c0102b00006020b0180a37601a493a020b0180ae000180876160301580003010580c0110b1b806020b0180205701b3d80020b0180ae00018082c0602b4d8000f018082c0610b03cdc03010580c057
  | 7, 0, 15 => 0x1868043f0b0180ae000000c04160304540003010fc2c0602b000069d010580c146018082c06028896ee03600082c065d815c0003010180a2217b00d24021f8580c0570000c0416608143ac00018082c06748158000301058180102b00d3a020b0180a1d70000c04280301444c00018082c050e8258006e018082c061e30000713010580c056
  | 7, 1, 0 => 0x4160301412a00018097e160287580003618082c0602b00006020b018422263700c04160301444e030d0082c0606015c06020b304c80602b8000602030143a22601b1c34020b0180ae0001b1c0416030158006b018080c05113000dc03010580c2160000c34020301444c000185850060281180000018080c051129ac06021f8580c057
  | 7, 1, 1 => 0xc0416780180ac00018580c050e81180003010cc2c050eb00098030101802056001f40602030040ac003580c2c0602811800020b0180a1d04b000000301018282250034006020b0180ac030d038041603015c000f010580c0c02b00006020b0180a3e60000d8002030040ac00358082c06028258001a010580c0504b00006021f8580c146
  | 7, 1, 2 => 0x602008143aa0f018082c0602875cd603010580c0102b9f4069d010580c057018680416030040ae000000c2c060a0114000001868040102a80006020b01802056079ac06020b0180ae00000082c060a025406cf012fc2c0602b8000618010580c0566d80d80020b0180ae004300c0416030158000301059ac0602b0019a03010180a226
  | 7, 1, 3 => 0x4d9ac06020b0180ae9b01868041603015c000f018082c060a300006027f8580c056611b806020b0180ae03600087e1603015c009b018082c0602b000063a0101802056000000602030145ea000180982060081580003011600c05113000a603010580c0560000c0416032080ac00018080c010282580000010580c1904a80006020b0180a2d6
  | 7, 1, 4 => 0x18080c015a8158007d018080c051130000003010180a0d50000d3a020b0143ac0363b00041603015cfa03010fc2c0602b800d6030107c0c0560000c0416030158cc0001b0004060288980003010580c010a300000030107c0c055
  | 8, 0, 0 => 0xc040600815406025f8580c056018082cc103015806020b0180a0960000c0416028754fa03010580c05601b0004160301580003010580c145018082c06028758d603010580c0560186804160301580003010580c055018082c2803015806020b0180a2260000c0416030854dc03010580c056
  | 8, 0, 1 => 0x18082c060081581e03010580c0560000c2c0602811400020b0180a095018082c060601580003010180a225018087e16030158069d010580c056
  | 9, 0, 0 => 0x3010580c055
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xdc260895b2a7d3f86b95b1c416c1db6affe00922e93e24959021d24800019040
  | 0, 1 => 0xfffe2db7fba001206fde2db7b2a001206b9db5c54919f64d001ff6dd903e2495
  | 0, 2 => 0x9461da4adc39fe48b2b825256b8001006e9e2db0b2a601b094600822b6e609b2
  | 0, 3 => 0xdc21da486b97b1d54d582c079161d24fb2a7d3fdfbbff7fd6b9ff7dded7e2c97
  | 0, 4 => 0xb2a1d368b6e009229461da4a0441da4a9061d24a23c601b7946a4e3b6b95f3cc
  | 0, 5 => 0x228601b09161d24a0001d2486b9fb5d5dc39fe4d4811b0404911b044dc200800
  | 0, 6 => 0x140000704400802b2a7d3f823de25b7dd79fe4f4d5e2c976b81914094684e0b
  | 0, 7 => 0xfebffff84c182c00ffbffffd6b91b140feb9ff68f93ff6dd6b95b1c000182405
  | 0, 8 => 0x4d582c026b9ff7dc94680c236b97f3dc000600956b8591c0dd79fe4a4d582c06
  | 0, 9 => 0xfbbe25b5ffb9ff68238601b5ffe1db6a6b9421846b9df7cc001e2495dc79fe4a
  | 0, 10 => 0xfea0092023c601b227ce0db76b95b1c4fff82d274d400802b2e7d3fbd931f24c
  | 0, 11 => 0x7d2d86b97b1f56b95f3cc94624a3affffffffd839f648d939f64db3e7d3ff
  | 0, 12 => 0x4d582c076b840180b2e7d3fad831f248fbbff7fddc39fe48dc79fe4b04400802
  | 0, 13 => 0x4d182c04fff9ff6a00400002b2a7d3f8ffe7dbfa6b81d348dd79fe4f94684e2a
  | 0, 14 => 0x946a0c336b9825056bd7b1f727c609b7946a4e3a6b97b1f4ffa009206b95b1c4
  | 0, 15 => 0xdd61da4a001ff6d8fff5b9e6238601b46b9ff7ddb3e7d3fadd6008026b8601b0
  | 1, 0 => 0xb2a7d3d8ffffffff946a4e3b6b800120b2a7d3f8b2a5d3c84d182c0594620833
  | 1, 1 => 0xed7e2c976b9e259594604a2afff82d276b9021046b902100fff82d226b9e25b5
  | 1, 2 => 0x23c601b6228601b5dc39fe484d582c07b2a7d3f9ffbffffd2285d3c8946a4e3b
  | 1, 3 => 0x6fddbdc749182405fd3ffeddd839f648ffffffffffbe2db56b91b140dd39fe4d
  | 1, 4 => 0x23c601b76b95b1c4b6e7dbfa6b95b1c56b95b1c49039f64db2bff7f84811f248
  | 1, 5 => 0xdc79fe4afbbdf7ccb2a5d3e8fba1d3686fc609b24d5a2c376b860195001ff6dd
  | 1, 6 => 0x23c00122238601b590200000dc39fe494d182c0501400002e93ff6dd9469de4b
  | 1, 7 => 0xffbdffcc6b95b1c46b9ff7dd6b9621b4a2a791d0ed600802fbb9f768ffe609b2
  | 1, 8 => 0xfbbff7fd0019f648fbbff7ddffbffffdebfe25b7fffffffafbb7f3fcebbfb5d5
  | 1, 9 => 0xffbfffddfff7fbfeffe609b7fbbdf7ccffbffffcdc382c00ebe001226fc00922
  | 1, 10 => 0xfbb1f368fbb5f3ccf93e249502c0012200420033e93e249523c601b7fffdffee
  | 1, 11 => 0x6fd5b9c6ebbe25b5b3e001226f9dbdc4ffffbdf7fbb5f3ecffbdbdc4044a0c33
  | 1, 12 => 0xdc31fa486b840184ffffffffffe5dbea0000000504480c03fff1fb6adc39fe48
  | 1, 13 => 0xfff5fbeeffffffff0001d24800004208fbbff7dd00000000b027d2d800400003
  | 1, 14 => 0xfbb7f3dcfff9bd62dc3ffed8fffffffefbb7b1f400020011e93e2495c839b440
  | 1, 15 => 0xfea7dbf8ebb9b540000804010000000014404a2a23860195ffb5fbccffbffffd
  | 2, 0 => 0xffbc2d84ed7e2c97ffe20933001ff6dded3e2c95fff9ff6affa5dbc8dc79fe6a
  | 2, 1 => 0xffffffffffe00922ffe7dbfaffe799f2eba791d000400022ebfe25b7e97e24b7
  | 2, 2 => 0xfbb621b404400802ffe04b2afd3e2c95fd200800e93ff6ddffe80d23
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe0101fff23fc1f8ffd5b1c41fc13fffffc10000e03ec000f23fc000ffd5b004
  | 0, 1 => 0xffffc000f20100000dc03ffff2010000ffd5bfc7fffffe07003efffff2013fff
  | 0, 2 => 0xfffffe07fe3ffe00f2013e07ffc100000c003ff8f23fc00000000000000001f8
  | 0, 3 => 0xfe3fc000ffd5b1ff0dc03e07f3ffc007f23fc1fff23fc1f8ffffffffedfefe07
  | 0, 4 => 0xf23fc000f2010000ffffc0000dc03ffff3ffc00701c001ff002a4e3bffd5bfff
  | 0, 5 => 0x1f8f3ffc00000003fffffd5bffffe3ffe07ffd5b004ffd5b004fe010000
  | 0, 6 => 0x1c000070dc00000f23fc00001c03ffffffffe070dc03fffffd58000002a4e03
  | 0, 7 => 0xfe3ffff80c003e00fe3ffe00ffd5b000fe3ffe00f23fc000ffd5b1c000003e07
  | 0, 8 => 0xdc03e00fffffffc00000e03fffff1fc000001ffffd581c0fffffe000dc03e04
  | 0, 9 => 0xf23fc000fe3ffe00000001f8ffffc000ffd58000ffffffc400003ffffffffe07
  | 0, 10 => 0xfe01000001c001f801c00fffffd5b000ffc13e070dc00000f23fc1fbfffff004
  | 0, 11 => 0x3ec1f8ffd5b1fcfffff1c4002a4038ffffc000f23fc000f23fc000f3ffc1ff
  | 0, 12 => 0xdc03e00ffc101c0f23fc1fbfe3ff000f23fc000fe3fc000fe3ffe030dc03e07
  | 0, 13 => 0xdc03e04fffffe0001c00007f23fffffffffc1f8ffc13ffffffffe00002a4e00
  | 0, 14 => 0x2a4000ffc13e07ffd5b1ff0dc03fff002a4e38ffd5b1fcfe010000ffd581c0
  | 0, 15 => 0xffffc000003efff8ffd5b1c401c001fcfffff1fcf3ffc1f8ffc10000ffc101f8
  | 1, 0 => 0xf23fc1c0fffffe00002a4038ffc10000f23fc1fff23fc1c00c003e000000003b
  | 1, 1 => 0xedfec000ffffc000002a4000ffc13004ffc13004ffc13000ffc13e00000001f8
  | 1, 2 => 0x1c001fc000001fffe3ffe070dc00000f23fc1fbfe3ffff8f23fc1c0002a4e00
  | 1, 3 => 0xffd5bfc70dc03004fe3ffe00fe3ff000ffffc1f8fe3fc000ffd58000fffffe04
  | 1, 4 => 0x1c001f8ffd58000f23fcffbffd5b1c7ffd5bfc7f23ffe07f23ffff8fe3ff000
  | 1, 5 => 0xfe3ffe03f23fc1c0f23fc1c0f23fc0000dc001f80dc03e3fffc101ff003ec1f8
  | 1, 6 => 0x1c0000001c001fcf2010000fe3ffe030dc03e0401c00000e03ec1f8f23fce03
  | 1, 7 => 0xffffffc4ffd5b1ffffffffc40dc031fcf23fc1c0edc00000f23fc000ffc101f8
  | 1, 8 => 0xfffff1fc003efe00fffff1c4fe3fc1f8e1fec1fffffffff8fffff1fcfffff1c4
  | 1, 9 => 0xffffffc4fffff1fcffc101fffffff1c4fffffffcfe3fc000e1c000000dc00000
  | 1, 10 => 0xfffff000fffff1c4f23fc00001c001ff0000003be03efe0701c00000ffffffc4
  | 1, 11 => 0xffd5bfc7e03ec1f8f3c10000ffd5bfc4fffff1c4fffff1c4fffff1c400000e3b
  | 1, 12 => 0xfe3ff000ffc101c4fffffff8ffffc1c00000000700000e03fffff000fe3fffff
  | 1, 13 => 0xfffff1c4fffff1fc003ec00000000e3bf23fc1c0000001fff23fc00000000003
  | 1, 14 => 0xfffff1c4fffff000fe3ffff8fffffffcfffff1c40000003be03ec1fffe3ff000
  | 1, 15 => 0xfe3fc1f8fffff00000000e0300003e0700000e3b01c001c4fffff1c4fffffffc
  | 2, 0 => 0xffffc000e03ece03ffc1003b003efe00ec3efe00ffffc000ffffc1c0fe3ffe3b
  | 2, 1 => 0xffffffc4ffc13e07ffffc000ffffc1c0ffffc1c00000003be1fec000e03ec03b
  | 2, 2 => 0xffffc00000000e03ffc10e3bfe3fc000fe010000e03efe00ffc10e03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 279 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 279 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 279 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 279 then wireAt i else 0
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
  | 3 => 2
  | 4 => 56
  | 5 => 1346
  | 6 => 2592
  | 7 => 475
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8e4c8f9d054c68a8
  | 4, 0 => 0xff6e0d92f4ca5ba1f1a3766ee533d81bde1cb7edd96c585cd8e9f395cf6ecdfccbf2de12ca893b43c87c697bc7a7fff8c3926793bd1aa5b7b919a13ab4404de7acc5b337a94bd138a7040931a5ab7988a0738a7699a1def997b99dcc94c1b12f8b4e73ef8ab56b5f844f004a787afc9a766de69d73e00d1a6e142b846abfa4836a1a444865fc3fa465238ed261e390c4551c90f8503827224c84b327461accac40c258873bbb4a7b390957f13452ba342ad55bd7295c1a8125d67515259b303f1fb672d31afb622f19a2abd6117169d81111341110a1b80408388353024e4cfa
  | 5, 0 => 0xc96b62d0c4fb3330c3503140c2f51810c0ad1f70c06bca20bf24d490bf153960b9c01db0b48d9920b151dae0b12137b0aeac8e00a78a5e60a592c580a3ada160a350da90a2da88a0a07724b09c10676098f29c50954708a093763450905854f08fee58c08f52bc408e9c98a08e805ae08e3add408bcc408086bdb070813ed8607a094c50782ed680749b23b06d7d66a06cfb0b9068a5e20065c1b560659101305d2782505a77e4f057789b504afadea04a4bc2a049133e7047bb5b60407bc5e03d1207803964619038582d50382dd3a02c265e30291de3d0243d8e0023dbb4401752be601432d3c0142b99e012f60a300921f800018f3c40017de53000900a5
  | 5, 1 => 0x17fd468117f74da517e430ae177f426c177828481770e145175412c3174cca21174b5abb174209fa1727dfb116dc0a2316ccf77d16b4c83a160d36df15ba183b1510fed214ca00b814979c61142d26cd140b74f813e6eaa913c8551e13be6cbc137fdc2e1378ef8d1373fbce13722c9d135e012d1321bb3a13159bae12ddbfca12cc991c1206a48711d14bea11a440ce111f903e11117d9810b032f8105da1f1105325f4102e12660fffd00e0fb469320f9099380f8615460f7b9eec0f49110e0efbd07d0ee1d0e50ee011f10ece47a40e7262370e44e3c10e0ef28a0dac0be40d7eef2c0d5992af0d358b550d23b8f40d1520d30d0ae80a0cf7a48f0cf63977
  | 5, 2 => 0x261321ae25e04e0025b795512597fbec2596ff5a259170d92542eb58254092b9253cc2752515808c251090a524f29bb124f1639c2496d286248cab1f2371b724230353b722d62d0a22af921b22622fb421d2e4ef2176ef00214590ad213934c82072b00b1f9413091f4525321f1d8d321f15fa291f13ed391f0466fd1ef72a831ee6a0421e95f39e1e84e38d1e8492181e3f81531e2cc11c1e16515a1dcd972c1da9c9601d4289371d158ece1cc7a3ed1c710c5f1c23377e1c230b221c1194591bb53ae61bb472ba1b03a2cb1adc826b1ad5f1001a86a68a1a5ca6f41a53dce41a1e057919fcdcbd19893b271969816d1945e1d11936d610191bb9761863cc61
  | 5, 3 => 0x31dd315931cf59a931a7e736317acda031640c09315fd2783136e55c30cc5e3d30bef30b30b43569308ecb70307bdf083076cc95302f784e302e952f3029b2c6301910452feb7fd12fdbeacf2fa7d0652f6984462ec2d48a2eb85db72e98bd862e7df8412e7945912e590e3c2e48ef092e1d284a2dbc04cf2dab94402d927f512d7e53222d76b27b2d6e90082d557bfe2d4076292d309fc62d182fe32cfcdb442c6b17d42af0bbf02a3b1f2f2a1e13e32a1166e829db428f29ce4e1c295c1a8128d2c65e28ba3aa628ba1be528a502772837be2a2810f55527f0917b275b3d612735b8a627203f0d26916f6e268c3bab2676dfc5265dfed3265422bc2632a828
  | 5, 4 => 0x3cbce6203c90fd083c449c073c2e994f3c16750c3bfc27d43bc697f23bafe2c33b5d3eb63b5789ec3b576e793af6c58b3af041bf3ad637c43ab43cc03aa217333a92ae983a9251ee3a57a0aa3a4596ec3a2fbc353a29296b39b8f9fc39b41dbe393ea7bf391bbd1b38f91cbb38f6b2af38bdd1b9387ecc3538667db0380076af37b0ce5c375b60ba372edddb371e360e371896cc370a847a36e8b1ef365bc017365875a7360f75903605aee43602d111357dd3fd3579c7d9356e2932353beac4353124fa352b09583525cd1c3504006b34fc310334e4229134b169dd342a422c336e065533242b523320d668331e993e3310b3493282cf1f3260fc9431fb910d
  | 5, 5 => 0x49d5258c49b94ed349b826cb4970f8c3496f34e7493186b3492b551948dd25c248d8123348bb14524806c1e4476161a946c7b96846c590264628e44046255ac14617139e45f6d75745bf42a245b472b245626c3244d9f6da44a810544492ea2a448eeb9743e3236343bf594743a3b578439be546437b46e14317b17b4306094c42826b20426d5238421bb17441bf745541b3bf16419da56641739ebe4101cdbe40f3514a40b64eaa40afc190409034254052417f401d2f263fcf46903fb6d3543f97a8c93f6bed2a3f628d4f3f346f373eff049a3eea7a0b3ebd2d143e9166553e8f4d813e87fe9e3e61e2903e55eceb3df654d53daf4ee53d113fc73cfd446d
  | 5, 6 => 0x5829b9c85818463457ff578157baf84757a288645778fbab573dde14573bf773571c8a685655561056485ad6561079c755bd0f4654d2fccf546b45055459a24a5456d28a54070b6753b8db9e5370800f533a9a6c5313bf9c52ecdb5052697fed5227fd21521e754a51a2aaef51919ade5191496951757f4a51365f4a512308ab506e7f2e50343a00500522014fa493d84f4132bf4f3e35e24f1965194e15a3a24dea4f584d76e3a04d0bf03a4d09940e4d072c984ceebcb54cee1ddc4ce84d9f4ce7ee744ce593704ce0e1924cb866b34cae5e3c4c94b2014c4910404bfc22cd4bf566574bf51f0d4b6e22a64ac213184a8ea1844a66ce124a5693664a3c280d
  | 5, 7 => 0x64394c8964365e7564175001639e2a3d6384b80c635d5c43634a8f5f633c2f9f632c83bf6324ee31630189e962da427e62924457628ad0ef6273e0756267c3b962633e126261d7ac61609062614192286118b59360f5e87460e50b5260df8e6f6071e05460237fda601b4242600af2b05fbdb9815f5204915efb92465edc4a585ed5916c5e9d06005e9a73345e918ebb5e87c9755e3c84565e00b2fe5d79b6975c988bbb5c8c0ec75c8419405c1aaff75ba028a85b9923ab5b44757b5b42b77d5b4142f55b2e24535b2b00f55af93d455ab8edb05a426ff75a019e9759f41c9459be054959922fe959847b0b5917122558fe9c0258ab615958789e93586b5fe7
  | 5, 8 => 0x707bc6d47063a8ee704be4616fef987c6f7857dc6f6c651f6f5397006e1112766dfbc39e6dd3b05c6dbcc3446d524e3d6d4ba3356d35ccf56ce27d0c6ce020e06c9e8d496c7e17916c34c55e6c1e6ef86bf9ffc06b9aaee06b927c3b6b70eaba6b6a5fa76ae0a6816acb8a7f6a8cf4976a35d24a6a33804669abb25e6944aad86925dff16919a602690f886268f4f4dc68ea98d268b6ee9168ad80c3683ddc4b6813567f67ec44fd6749f933671c289a67189ea766eaf36d66d956e566d7d48166ada643668a721a66867d1f6672f4dc66660fa6665f90e9661f2b25661d6a9a6616cfa265b2e16d65a06aee65866047657646a9656cc0ad6513da5865028c0a
  | 5, 9 => 0x7b4e62e17b444fa37b1b024d7ad2567e7a6f9a687a6bbcf47a23a1d57a18fcc9794f2377793c179c792c42d17923caef7911930778e7336878a90d8a78a20490785141c8780dce5077fefb5e77da65f7779ba2e8779648bb7763a81976f2dfbe76d3ae6676c1bfd7763e592c7625c4c775ed35ed75d0e669758d4d32758b2fa4758aa75a75857ff1756b588f74e7357174daa42974bf80bf74b5e173748031cf7400628c73ccc43c7350cf8d734188677301513372ef62e77228864b71f50f2371f0356171cea99371c4c81b717937c171707f3d71687b49716827b07167d63b713d3bf27115faa970f9957d70e7de4970c6a36c70b7395d70b6cd0c70ad210b
  | 5, 10 => 0x88d052ba88c0cd88888353e788834350885b707d8814691d880b65c98762422c8753421c86d32491865a825085f3f76c85df528585bcd5b785adca44858f18168582a35a8549777e853e62908534b4728469d8a683f0763983d52f2883ad2b2a83aabd25839911aa8393328c8312bc7182da8cd1827f295a824966f5823f9d0e81facdf781c070b6819ed115818efb8b8187571480fe78ee80b4b8cb80839af18081705c805e468080040c347fdc99c77fcddfd87faac7ba7f68c0de7f4d77487edc7f267e9f9c477e516bd17d6404177d1009c37cc089697ca56bb77c7db0147c7bec387c39bf537c23ad047c1ba1ea7bde9db27baf759b7b86ccb67b64adae
  | 5, 11 => 0x942a412f93f1c2a393ef857993b5cbb1929a28fa928514f291e376fd917d68a3912b7fc291082d0390fbde0990f5ae6790f27f9d90aaf6da90928a199043f86d9013f0868fca14058f99029d8f8d55358f57de958f4f16de8f212e328f09cdb38ef8b4dd8ef12dda8ee639c18e9b14938e8f4f568e2c54c78dca1a018dc62e8e8d8e69198d6613338d28db0f8d0054998ccabc9a8cbeb1298c8352068c5c6ae98c49f3738c1ce0248c1055638c0fe4ea8c00798e8bf3afb68bd803db8bd1021c8bc7d4778bbc43128b2196e98ae7255a8ac7ec5c8aaf3fb58aabc59c8a56e6de8a3f56048a1ed24c89e7850889cb059a89b2845289a11d6988e6153488d98041
  | 5, 12 => 0x9e105a449df62bff9d7eca6b9d4a388e9d3f548b9d02152a9cc9ea239cbe93b19cb1171b9c932ce49c83d8289c746f8d9c645c199c574d729c543ce69c52790a9c2757e19bd459339bca12009bc3a5e29b6ea1f59b4dea5b9a8b09629a7d98769a709d3c9a5f86559a4249c69a38bc2d99fe382699eec8da9968b29c994b242799212b7c990300c398fff70398fa57c198d6596698d59dd9987977fe98773ad4984234c8982961c097f8086697b133a697722fba9756adc3971b06c796973a419675c8b5964b00c69629c0d095d3acef9562a686954b719f953b9c4b952f787694fa12fd94f2743e94c31c5a94c28bf894649014944a26da9442bd899430cc42
  | 5, 13 => 0xa9cbda11a9aea2ada936bc1da934affca897e6f5a859e0b9a8534cb4a835d8cba7a593dda79633a7a790cadfa7489be1a6adb0c4a69dfedba69aef04a68a1a12a67a8be9a5ed0177a5c2a7c7a5ab7988a52bc9e8a50b4144a4ec8620a4e657f5a4d271eda49e7f3aa437ed3da40be745a3fa5966a3f37754a3c7cd10a3ae2370a375b4a3a33fbf13a3345a41a323d4aca2c54866a2b2fb03a2ad5ddaa299f4c1a26a8effa24a854da225fb69a2258efca1f9aecca1bcfba8a19955e3a17b5c1fa166bda8a0b02b82a0946163a079b4eea05a27c3a03ee4f4a034daa6a0195236a01767899ffb44ff9f5666b99f3004f49eaf0baa9e6014d89e3732cf9e33a929
  | 5, 14 => 0xb5a55f38b57251ceb5393358b50ba07db4f62de0b4f3b722b4d56371b4d30745b4ad4a43b487b4f9b3df82a2b3c84f75b38becc7b35da9fdb3276af9b31ed92bb2d406ccb2806ea3b2806d85b26072b6b24b65d8b1ef0574b1e904ddb1b3b914b16f7c6ab13d384cb1115729b100c8e4b0fb731ab0e2b5a9b076c7b5b0754b6cb06d4629b05a671eb0252ff3afff11a5afe7df5aafc597e5afaa5b96af424680aef4c3b2aeeb5503aebedf73ae7164ffae4c5171acdec981acdb020facc64348acae02f1aca1496cac05b5dfabffb0e0ab67d5baab52b9b8ab2a1b37aaf442e7aae43f91aabaaf7faa9276f3aa877fc5aa85cc87aa70be28aa108c54a9cd312d
  | 5, 15 => 0xc04eae55bf26cb80beb00d27bea13a40be85ee52be7f923abd63643dbd568359bd4ce980bd4c0d55bd2303eabcb4dec8bca2d123bc9aaea5bbaed1ffbb9a32b4bb90fc2abb663c00bb4c1fe1baf6c9a1bae89121bae1c803bad43055ba807dd3ba606932ba5ff96dba0fc27db9fc0323b9fa0729b9c346d5b9b3720ab99cb93cb92c785db919a13ab9195ecbb8c53425b8904d17b8721befb85004d0b8310683b82a8c44b80de697b7f36b55b7b9d363b79561c3b78b012eb787c078b77a0ef7b73c96b3b7323898b7009fb3b6d31b33b6889796b6711dbfb66dc713b61b858cb6158cb0b60b6c3eb5f6ebf9b5f3dac9b5ed0a81b5e156ffb5d8b3d7b5d5fba2
  | 5, 16 => 0xce2c7b6fce2b8dcbce09bedcce0386ebcd663ec8cd5421daccbe5af5cbcf4fe0cba8c622cb8ccf13cb6b1e10cafb66f7cac20661caa5aecfca92ebbaca894606ca474afac9f50c07c9c308c1c9a33147c90d48efc8d1f6c3c8a7bd48c88f6738c86e73c7c86dfc8bc7ff2b8fc7fd718ec7bb74f2c714a79dc70a00dac6d97b3bc6c34182c6c2867ac66deec0c648a0cac63e0eedc5a03213c59f0ba7c58a9161c50e44b4c4d157c7c4a98973c48688e6c4778142c46ef096c44398a1c3d30a20c3b53e65c3b09264c3629340c355f32dc30f16e0c2b17e7ac26cbe21c251c5e0c20a8f46c1fde52bc1eb1998c1d93ec7c12192c2c0f46c15c07c3429c07979fa
  | 5, 17 => 0xda36863fd9ff7751d9f37773d9a85ab5d982cc04d98186fad975ad84d94e2c3dd91a46d1d8e91c59d8d4a0b3d897ac7ad848c9f9d82c6218d73210c7d72e22c5d72a2358d6f7d18dd6ac259ed655d413d6413f02d5dba21bd530434dd4ebbf4dd4de121ad4b7fb7bd4a60d34d4a18573d47e37e3d43cfaead41f289ad4129b40d39864c6d34f6405d3429aedd334bfd6d3321019d30c442bd2c99f3ed2c03270d2917437d26154cbd2431a9ed21456d5d1b6ab7fd1b5b3e2d1b1bf5ad1461050d067ac10d00ba3bdcff27589cfd1bc14cfbe6c2ccf80e868cf62785ccf340f32ced40802ceca8ad7cec1e1d5ce9cdcbece86285ace4cd43ace47f1d1ce3a191a
  | 5, 18 => 0xe6e235bbe62afb0ae6213b47e5dd4eeae594aacee55a902de556fee3e533d81be52c3b82e50560d3e4bc4dc6e4aa83f8e4a1f754e491d97fe43552a9e42b27eae3e807b7e3cbb93ce3766257e3619fa2e2dcaef4e2d9d121e26d4c0ee2442ae1e235bc6de235302be1d471fde1be5abce12a5790e0f22c89e0ed3e26e0c261b6e04a61dbe02e6213dfff255ddf8de64adf4974bedf04d144defe4631def9ed36debc6972de77c712de748d0bde5f7109de0ec465ddfd7e52dde596b3dd7c197ddd4de95bdd4d27fddd466ea3dd2b4329dd255d43dd229a27dd1d43a5dce368d4dcd9a843dcc976f3dc55daffdc0562cadb1e9c3fdabe0fb1da8593afda7237db
  | 5, 19 => 0xf45689cff43e3b4af3d732e6f32c328af32c1d82f31d0618f3147394f311e05df2c5618ff29e4874f2898410f2751195f2276a11f210bb7ef190df77f176a3c2f152e48df0d14adbf09f7154f0892777f0226702efaf8874ef72843cef134506ef0a9c04eea21733ee9f340dee8cbe39ee7e32e6edb3481ced9e0407ed5efe83ed3e9401ed3bc9a3ed34d596ed0ea2f6eceeee67ecc0295bec5e1b31ec38a7d3ec0735e8eb942d24eb905677eb600b8deb56aa64eb068caaeaa21914ea1a61d8ea129103e9a859a7e9811c77e9720749e96b692be969a5a0e9540c4ee94e7015e93e0719e8602fa3e84cca77e842d56ee7d665d6e7d5b861e787f06ae71d9568
  | 5, 20 => 0xff3e8021ff3065b5fed4d303fe9d2033fe531b27fe4b19ddfe35fddbfe0a371cfdf860e8fdbc2385fd281facfd23eae9fcf3d077fca003c5fc95db87fc8a108efc52ceaafc3628fdfbdeae14fbb2da94fb9aaff0fb2bc16cfaca2948fab9f1e1fa996025fa7c18d7fa670b1bfa405a4cfa0b22b5f9e1ebd9f9ca0445f9ac2fb7f992f49bf974d32cf91bf988f84c91c5f795952cf76da53cf711396bf7089d99f6fcc6f0f6fbea93f6d43181f6b515c0f6955b3af65ea178f647f8d3f62f5e44f6114743f602b22af5e5cb5cf57e7fabf57ba1d8f56f804df56c4c18f514a785f4f352a6f4cb782ff4afc5fef4a9f5c1f49d8dd2f48260baf47c9a06f45cf358
  | 5, 21 => 0xff8c2842ff470060
  | 6, 0 => 0x5ae651205a8dc27058fe465058847cc05616d1d056137be05427a1e053fdb7b05361b0c0514ee4f0514dc93050397dc04eed91704e60a0004c4592d049e6a0c0471105404407216043f57a20409e18203f01e2703d375ba038afbb30352024a0346939a032b66820301141702f700fd02ef017b02e92d5f02d4e18702ccca40028140a0025b34d9025a0a1d02447f30023c9c4d020f46c201f5752f01b7983601b046fd018b3ef601487c400130bd51012cf57e012b00940101d65e00edfc5c00e448e400d0f13400cb9b6a008d273800844ac6007e1eec007b96ce0072984b007238fe005e6a23005880d6004ca595004573bc003d6e7900384072002a8f6e
  | 6, 1 => 0xbcd63640bca58cb0ba5ffe80b61247a0b4a21610b432dcd0b2c56a00b1c48310b0c4c850b08caf90af52c990aec0c210adf02e80aba589b0ab1d8100aa458a50aa1e3370a3091820a196ebd0a11b0e40a00bb0f09f4f60a09dfeacd09d09c0609ca2f790990187c098dab740988474d097b227809727e5c0968ea900959bc7a092d16930908532308fca0ad08ef2cdd08ecc81e08e9c98a08d19b0608adb24f086c237f07d4066807c4380207baffa207b7e86a07a4266d07a1365806eb7e8706e1bf7806df55bb06c7cf5b06bb19a106a6168f06a01d97069e79d90692cc3b06922bef067a0764062a22b505f81aa305ebaddc05e5b50005c7144905c2e5b8
  | 6, 2 => 0x11b115f811a9671711a0cde811958b27118f654f117b9b0a115fceec115886ef114741eb114444901140a461112d08c51111d7a311055f371100b5f310cd3776109c7a331047ecf1102e12661015036d0ffd50880ff7f6d70feba7040f7d17950f7c6e260f73c17c0f59cb8f0f4c06390f2a314a0f190ee30f05d28d0ef839870ee7ff790ee40a2c0ebcffbc0e9f36a90e88dd680e7162900e5ad47e0e5616a20e28fd9a0dee37fb0deb5a060dbb5ba00d955a9e0d8a78630d894ba80d4c7de30d15dc7d0cefb4670cb8ef060ca45b3a0ca0a5620c70a7320c6b07590c678d7c0c2246650c1405810c0820c50bf8e2700bf0396e0be013b80bde243f0bdc0e82
  | 6, 3 => 0x182aea381829c0f0180f97731802d5ca17fa5bd417bae16417ba74cc178ca3f4177c3c38176b1a41176629e4175412c3173d961e173a6d61172dceea1720d1bf171b592b16f5c69b16c52f6016b4c83a169d6a0c166f1c2e163e9e6115f6247315f1ee1115ad91651581008514ef6d5d14de6d0414d98e2414bc681a14abc54614960e58143f18e614356161142d26cd1411d72414094a48140214ae13e581fa13c2256f13bdfd7813aa43b213a33270138566b5137fdc2e1377275b1375a6a1136930db134ab733133dbecb133d97ff130e81c812f3181e12e1a01512a2c9fe1255020712483c3f123608d91210df1811e6531411e5f15511b2ba9c11b1fb57
  | 6, 4 => 0x1f35f3c21f2a5c971efffd8f1eeef0571edc98511ea168a21e9c62e41e9c1e581e8492181e78d96c1e7543a91e5650aa1e53b2071e1a2fba1e0a5f821d92e6271d8fa3e31d6753d01d3667181d27567b1cd0dba81cbf25c11c353e581c2c9dca1c26a4bf1c2539241c139a9b1bf470101beb6c4a1bd883b61bb76bd81b8dc8a21b5f9adc1b5235001b37de001b0c39401ae6a9b31aa6f51a1aa0064d1a9f58811a74ad3d1a720e0c1a6a4a2b1a5963931a50f1c01a3db2c81a2b111d1a1222ad1a04038119d207ad196f1ee6196b3a75195a4f7b195302581924a6621920166f19011bfc18d2623518c750c718bb7a53189ea74d188ca8ea1874e8e7184a1d88
  | 6, 5 => 0x24487e4324424416243aca50243386d5241e75d0241d4d1c23e9c98723e4002023ce03cf23cd840723aa41502385a21d23838b4b237b1c76234f2385231d206c2312c33d230ba6832301f35422d7a0e922bc7a4a22905ac02278b91d2264a94e2262cd00224a02d2223807c6222a145e221b0c022202185b21ed487c21e5d39421e0948021de4b0821cebffc21cd22af21c8fc3021c873e221ba231321b8d82e21b6216221a9924a218afc002185dc32215e6af221074a232103825020faef9920ec007520b5ba5920ada2c3209b4ff62091f630207423b8205ddc1920324386200b068d1fdc535c1f8dc1171f7033c91f6d56951f612e861f57c60f1f452532
  | 6, 6 => 0x2b7765592b68d8932b33750c2b31d88b2b1847f42b13ed9b2ae5a0362adf57cb2ad312412acc5ba02ac37c4c2a8f71962a8899bd2a7de32c2a15b8682a14fa352a10aad12a0b91be29f6817729f57db929ea8bf929e43aaa29ce8d8629c39fc329bf584329b2ed522988f4a6297347f92966ff6c291d929429018ea228bd821a28b930c12877f1b82875c03a2846b1d62842b051282fbf5827f6552627d9ff0c27c638b9279f064627982079276b191027421708272344952702391726e19bf926cd203e26b5e28d26abbfb126909299263147a525ec1bbb25aa274c2596ff5a255da87e251e7d0d25157a3824cfd48024c565e924bc818f24af411b249a1512
  | 6, 7 => 0x319aacf93175c2f43165f221315eddeb3159f0bc3145bafd3143d5c53130f11e311dcebd30faff2530e710b830b5a7a730a95f2830748fec307307053050d7273042cb2d303f035a303e70de302b5ca53016d9b4301552d13003566f2feb7fd12fb357da2f64f1df2f3058612ece6e812ea01bea2e9caf902e4829542e0d70a82db5bf032d8b6c982d6dbe872d5aacaf2d55b0c42d4c81232d4c41cd2d240ac12d1e11ab2d08502e2cdeb0ac2cced7b12ccb24ed2ca97c632ca0dbd52c999f432c9277b42c7ae80c2c66de412c62f80d2c5399fb2c12c2762c11ee362c06f89e2be9e0e92bd5ac642bd02def2bc164112bbcac362bb6a08a2ba0e59d2b7c8cba
  | 6, 8 => 0x3799e59b37916e363763c8813752c90a3740918037397a4e372eb3bb372683663710fa3336dcd79e36c63be936b25e0b3654b14c3645a90036305869362be7c5362219d235f894c035f1639735ad773a35a2d593359b38fa3593237a3585e6253583217135745e4b3527df7d3504006b3502a11b34fc63d234d5892334d0ccde34c44f8734b01af6349e05c7349424f7348c76163434db8e33fab3ad33ec86d533dfd5ae33d6bde433c3d5e333b54008338ab390337f4f9c33214405331e190f331424d132ff9e0732f7c68332f67c0032eee53b32e843e632acd74432731c7c32596b613258a17632510655323d745e321f1ebd321806a03205e4bd31d28e08
  | 6, 9 => 0x3ed68a613ec97f633eaf64b33eab37e83e8750fd3e82aa4f3e72efb63e6f38e83e4c38233e390df13e2feb923e26948b3e1903d63e084d953dec0ade3dd50fb43db97ba43d9e4e8c3d6e2c573d2f26d33d0ebc513cef0daf3cd7f4843cc1f6363c6da0a33c5b1d4e3c53f8d03c39cde43c16750c3c08d0233c032a9c3bfd31913bf267513bb8f7453bb669163ba6b5dd3b6818073b6455743b576e793b388eb53b2eca0a3b28c1d23b26d2b43b034c3f3af221943ae9ce7c3add7e753aad94143aa47c063a85c5783a1ad8d53a1868773a019def39f835d839b86827393b917b3924349e3904469838f6a34138901a7f38840a5537ed8b3037ebb3b637d1fe0d
  | 6, 10 => 0x46671f6b4661608f4617139e460f770545dc8d8145d2da7a45c9a95745b7a60945b3815c457ab4cd456d39394558234c44f15e3244c955cc44a66152449ba07f4498653e4496e36044774d60446db62244653e404452890a4426d9c5441f0b1543aa6ef04391b9cc438880b24380ce22437630b44354a442430718c442fc5ada42fc45d242f4dd4942f49d6e42ed2e6842a0b93142892577427ef6314277320a425cc50f424fa5db424539e5418cae34417deef6412ea93e41109379410db20140faef4c40b1bea740a1732b40594fc740371b214011d0ed4000f4103fc757a83f84ea353f6736483f5f6e2a3f4a0a253f42ac8c3f155dd73eeadb903eddd483
  | 6, 11 => 0x4cef03354ce84d9f4ce8094f4c9a35324c7768a74c499bb24c4079e34c1f97ab4c1efb7d4c10287e4bfc22cd4be6976c4ba6bac14b892c174b7c5bd24b56d4d94b4df22b4b34c24a4b0d53b64b0a01de4aeed4c64ace58f54abc2d084a995b454a6f9d344a4ec00f4a448f5a4a24966349f61f1b49c118cb49b826cb49a5458c4995e515498a561049897a244970cc8e49631ceb493d1ef9491a7cca491a0798490e4c664902dbc448f62b1e48a43753489758be483858184832244b482605aa481d03c847fd92ed47fc24ae47707c16474218b2470ecbff46ff5dd146ccef4046cc12e346b0fd4046afff2546a41d89468e4a144688141346824c8346691617
  | 6, 12 => 0x5443881a543d45d353f5799353e31fd353d1407f53bc6efe53767504535a8c1f5355dc6e531e138c529ced2752928e33529090545242ab13521497e25202ca43519e1344519149695188f989517269a55166051e515b7e665142afcd51356abd51307d8e51277911511466a75113558c50fc70ea50d3c35450ae33c75097bce75084d2bb506e7f2e5035c8c95014fdb04ff25d8b4fe91c144f9553574f8d01c64f6887d84f45f8dd4f1728b04f11441f4f0039e94ee53b074ec423294eb8e0a84ea983cd4e69fea14e3499d14e32eab74e120b6b4de333114ddea6f84ddb96784dccdb544db4bbc94da364de4d868cf94d5c69ff4d42742e4d386b594d313981
  | 6, 13 => 0x5916ad9958c5430658b3d624589f87d058771c2f584dba2a58272b34581fa441580dc46057efe34557e5053057d54cb357b66df357a8c74d57a8497457a6cc6357a065a5578c603c578aea25577abfea57733f93575286145702f98556fea4e556f64b6756f48d2756da3b58566d0687565a867056430671562f31165625c89f55fa053855e94f9355d9e04755c9319b55bdcd8d55bb59ff55a2a0755581772f5580c955556ff8b7556f845155659c3d5560bd5d55553ec0552b9e1a5528f8595526bfc9550dcb4154fcb94b54e8cc6554dfc56454db774d54be25a1549adc595483fc3e54826a5c5474e47a54702f57546b45055460e8b75459bd415456d28a
  | 6, 14 => 0x5ef0640d5ecf37805ecbf8cd5ec168625eb876485eb1f9355e850c2e5e81c4ba5e545e7c5e428a875e39395d5e0f9ac35e0f66e05e09a81d5df55e6a5def90a85dee83095ddc3dc15dbd96515dab79635d97614c5d854b205d7c34345d73e6ea5d52115e5d4ce8c85d498c765d31bbb05d0246d65cdb44d75cd233705cb65ad25cac685d5c737ccb5c625a425c32f7ab5c2ffecf5c105ab65c0581cd5be879b25be4493d5bdafa475bd964395bb5adc85ba028a85b9368795b88e5c65b6cb8cc5b5b18b55b38b71b5b34faec5b16d7eb5ae23bcb5ad564ce5ac8c95f5a8c2bac5a1b908959dde1db59d9d78f59cec2aa597aaff3597a62735965ddce592498da
  | 6, 15 => 0x64877f8f64828e596467c4b1643bcb12641f28df641b4c946407f67563ffc1c263f7f19063d65d6363d33330638e950c63788b3d636d759c636b9e6e634917dd633ac85a632c83bf632b3114630cc18962fe4fc862d82a1362c556f362bc853c62915d786277460362630fda625fb249624a8f4a623d509b61f8db7761e55fa861d226a7618f9636618ee9e06174691e6173da806161de6e615f5498611226aa60e1a5e860d17c1e60cfa8bd60a17b5f6070ebc7606bfe98605e4048604338f9604334d86033e78f5fb633b45f9de47a5f8491825f7a2cb35f723f935f63c78a5f5cc1525f347ba65f32d0da5f13afef5f10b2e15f0eec195f0374325ef753c9
  | 6, 16 => 0x6a7ad8bc6a7117196a6fe8176a51b0296a37bd9e6a333ab769d8b9f969c7776269c6a9f2698be1a869895d1b6951cd95693d0fba6935906969253ff169124e0368d9689668c3667268759f9c686c1f156833f4b1681f4fb2680be3aa68028e1467fd0a9567d2b18067cd6ed167c775f567b4391a679fdd38678c05dc677765eb6768cb3267542b2d674c6b7c6741099567306ac567243b1367219c706718a58466f93e2666f6b30566e558d166e3753566c4266566c37efb669d1fcd66916edf66802b01667202b2664ca8b26643b58d66415376662e0ddf662cdfd1661002d865b33e666598114e658dfe47657fd3cd657ecc5b65231956649f6744648efadd
  | 6, 17 => 0x71ccea3671a30d3f7167d63b715e2f1b71471750711504e670d5037b70be075c709ec0b1709a48e4707bc6d4705edff6703596b67026a4b66ffab5876fc260496f93bac36f60b0216f559dba6f29e8a66eff1ea26eef96c16ed965846ecf588d6ebbc7d96eb6c8926eb36d2e6e9aaffb6e3b815b6e20cb9a6dfce96c6ddefcc36dbd23096db822146db1370c6d8bc3ae6d7575c56d676eba6d5cecc86d2b11b26cf46a376cee0d7a6ce5c4806ca1fada6c963c7e6c84a0df6c605f256c13bb376bf371d96bf35fce6be1bca96bca2ef06baceb596b87e83f6b8547cd6b70eaba6b6a5fa76b4bdbc06b4aab856b2d61ab6b15673a6b0060486afa42816acb8a7f
  | 6, 18 => 0x77d9f84377c0b9cb77c0a98777b90ec07798e2ba777d593577748f8c77398d44773843f97737bd0677236822770e328a76ccd83976b0c82a769538037689d4157682e805767fc3f9766628aa762e272376244b0c7615272a75e6061675e12d5a75d5b2e975b07650759fbe6d758a8c76756727aa7557fc17754611237540f24675374a2f75347fec752a9aed750ceac574bf80bf74ba2ced74b2041f74661b6e7439b3117436c2fc7400abab73ce233473cc67fa73a8733e73a54848739c31ca738d344573774c1c737579bb735d5bff733a260d7334067d732e8fd47329465972fe348872df9ce372d94a8372950c94721937e571f6c46271f5857771e14195
  | 6, 19 => 0x7e050aab7df748e37df55b907ddb7ec47dce9c877dba646d7d95eb8a7d7c54857d62a7a17d5b77607d5146ab7d1fe5727d00c8167cf5af417ce858337ce24c877cdfc4c27ccd03947cb1d1a97c8fff5c7c40267e7c38ad257c1ba1ea7bdbf3907bd98f817bbfbdee7baff10b7b7c538c7b67ecf27b5e3e907b506fd77b4ec5cc7b34c34d7b32bcfb7b27a2c67b204fa77b0c15be7adafec67ad601e67abdbfc77a9d1ebb7a542a2b7a4ed0b27a4229387a2360f27a134c4a7a0b477f79cb17f979bcb67679b0646179ab692179ab63d779a3825f7993a4dc795b0de4794e7baa792c42d17923caef791c2e5678d660a87885e185785ab0c47814e9a077fae6e4
  | 6, 20 => 0x84c5bcaa84c0ef4f84b477f38481922d846280d784319e2984013ee583ff3c1183d75e8a83c2805583aabd25839484ba83918a0c838f031d838bdd6183838a138383750b837afb38835da4d3835abc048355cf38834534f0831ba83782cc691e82977b4e82867ae582741b088249247e823124e482168d298204658181b29110819f81f98180a3e88151f4be812df404810252a180e13fa580a99e7a808f1b5b80538a1c804acbad800c196e7ffebd7f7fe6bc2b7fc2206f7f8cc0867f841ff87f81e0dc7f720ac97f6626e27f5d52f77f3856a27f17c1d87f03dc797eea3cc17edcbf187ecb957d7e4e20917e40aadd7e388f657e257dc57e254dab7e07ade5
  | 6, 21 => 0x8bbda77a8bb319d68b84ab8c8b7f11f58b59ae0e8b2d67068b118aaa8b059fda8af868e88ad2158a8ad0cf538aceb8458ac1b5748a9f60008a66c2f28a59b2ad8a408c358a3f56048a343b478a2530878a0aa9428a09c7898a05310a8a01a16c89f7fbc789bd03a789957b9f893cd5f8892a7a668926020a89139c8c88ebe56b888d80a68872538e884ac78a87fe801e87fb2daf879ddb538795fb3887848a61877ce6a8876a569f8752edfc8728a10886ff062b86dce9bb86cfcaf886cb87f886ba020786b8da3f86a7af518663bcba862573568602c54d85ff0e1185ec4934857e06388579d7df855cdd6b8556609f852a7c47850f819484ec6d7984d970fe
  | 6, 22 => 0x93412b5493409ee09316846b92c834cc9295f65e928514f2927d8a18925650e1922e99b1920b75779209cee691d7e4ca91b409b191852a23916c85bd915af28d9145f0ae91356300912c85ed90eb91b890e289d690798cc490530c4b900a2c4e9001bed48fed57768f8672588f850bf28f6c6a408f4b52628f400fe18f373cf38f1843588ede9c398ed5ab748ebfa1028ea3d6e38e97a4ff8e89fa008e4cd8c98e120e2d8e09bda98e083f988dce9b868dcbe0b08db76d598da1f6a78d9cd6c78d990ef48d73380f8d40dfab8d33799a8cf5ae908ceadf398cdc54a18cca83998c14c4578c1199e38c1175f98bf6bb2a8bead2528be4cc038bd521648bcc5024
  | 6, 23 => 0x98367241981dbbf9981c0a559813d6c79812195e9807e41597db83b097ba4862976f46fc97348d9e972803e596f435c096a6fb6a96a6f38c9695b87696707ecc966bc4d59669057396610f80965974d79653a0bb965060d4963d6fc2963cda48962dae189621ad30960f470396093e8495f0f0f495efd11f95ee77e795c6ffa795c655aa95adef0295a70fa995a07ec5959bf763958f6af295849b0295751cb4956af23395574dd19557469b954fc74a9521500294fd2eef94dddabc94dd9d5394d2f80994cbfddb949ee1f0946a4f0c944f67579442bd89942e04ef94246b8d942401e093dc600e93bd95bd93b60d1d93a7e1d5938420599373ddc8934b6f31
  | 6, 24 => 0x9da8e0bf9d908bc99d86dd349d52e1579d4d8f379d3b71db9d3204329d27d37d9d0d29209cdc188a9ccc3c139cc5f8c49cbf3f6a9cb109e29c888f039c5c5c439c525fce9c1938909c1825ab9bfd8f199bf3e8059bb01c539b5418ef9b5023a29b3e4af69b2b3beb9b22b9449b0949cd9ae2fb339ade7bad9abbc7df9a8045109a7582839a6106c89a57737c9a52c89f9a4e0b059a2897a799eb08a299e3f0db99c2fb3c99b1140399a54ddc999ddcd299934348998977239984109c99630dda99454893993dc5af992db4d99901af0398ff27d998fa57c198f2bb2898c5d9dc98aced7a98a5a36f98a08e6898892b1d986b39089864ec5d98506819984c2d2e
  | 6, 25 => 0xa44d6ddca437aad2a426fadaa4161404a3f4a4d5a3f32bbba3e855aea3c7a95ba3bffb04a3bfc678a3b4d4b8a3ae2370a3a686d7a37fac28a37f665ba37f62bba36816dea345273ba338f547a3332d5aa314574ea2f61766a2e3e7eca299e595a262550ba2340274a230961aa2209275a218dc16a19aaeeda17d3376a16c3686a145a79aa11f9084a11c846fa0e8ff4da0ca6832a07973e4a05adb58a02712c29ffac4cb9ff96ecc9fde38d19fd7adf39fbbaadf9fb6d0a99faef6e69f74bc289f6ab3669f5092c09f48979b9f3fa5819f0c3b679eb4547b9eb22c079ea3d7ca9e72bdfd9e2d2ef39e105a449e0de6089e041d209de305429dd694869dc57b0a
  | 6, 26 => 0xa9bcb96ba9968b66a9495659a8f9c56ba8e73a75a8db2695a8cec452a89312e3a871fab0a8640d78a8549e0aa848e060a8457943a8280b81a818c309a811cc55a8076183a7fccd0ea7eccc30a7e86e84a7e5cfe1a7db9f2ca7be9feba7ab6a4ca7a8cba9a7806d5fa76c880aa753737aa74d65bfa7402bfda726922ea6f535a7a6ded06ca6b53d18a6b44ec7a6b296d1a6a73267a6938491a674ab1fa672d1b0a640bdcea63606d4a6257e60a5e0a217a5bd157ca59a76aea541ae18a53cc06ca525a723a51aacc8a5010919a4edf8e6a4e813b4a4e60e66a4e290b3a4e1025da4d7bc4fa4d65e63a4c9bdc5a4c4559aa4c2fa4ba4ae90ada4977c21a46ae66c
  | 6, 27 => 0xb1e05bb8b1d9b068b1717a88b164e5ecb15f024bb13204fcb11c7d80b11b5a91b1130eaab10212e1b0f29158b0c610c4b05ee0eeb0165ac6b010bc9fafc067edaf9cb6adaf76c5faaf74eb1caf55dfa6af4cddcfaf42f712af21df34aed83f36aed0c42aaecc753faeac72a8ae962dd4ae88b300ae5b7d1dae417a9eae223ad8ae1b8f93adf71576adaa1e6dad9adac9ad7ecabaad54fc4fad4d82f6ac8f07baac8e6261ac8bf524ac7aa112ac635487ac5c3717ac544190ac515e29ac4c7172ac2eb177ac22d016ac1e24faabead847ab9b0fc8ab8006afab6c1705ab694bfbab518f67aaf71750aad60166aacd60d8aa8b451baa44cad7aa447457a9c444e4
  | 6, 28 => 0xb859688eb855fa5fb8128e84b7f24659b7e37ecfb7d273fbb7b301efb79df201b7965c42b75b5db7b744daa7b73e557ab6fe90b7b6b996e1b68d9660b6698126b6629aedb65ac316b658a79cb656a56fb6522288b651ec41b626eda6b61f06c8b61db47cb61a1033b60983fbb5ee56e3b57251ceb559476bb52dd36db5234b8ab4e52d70b4bdf235b4a47a03b48d5b39b41d7d9cb40974d9b40686c5b3fe7b55b3e48b38b3dad92ab3d2fd2bb3b2ece0b3addcf6b3995dbbb37579e9b358aa54b31ed92bb3194afab3172bb2b2fcac0fb2f51681b2d69316b2c963bbb2bbf311b29cd418b294cff3b27df39bb2490e00b22053b9b20bdbfeb2073f29b1e0647a
  | 6, 29 => 0xbf1e5134becbe1cebeb3f465be771318be6e3ba0be5d603ebe35f7eebdfb91c2bdcbebeebdcaf761bdc60a32bd92a4d2bd91fd8ebd880497bd4c0d55bd05f545bd04b318bcd55f2bbcd172c8bcbc36e3bcba5d63bcaa8a54bc9382b4bc82f32abc7a8dd8bc2b3f48bc26c126bc24632fbc15134cbc09ac58bbf1f28cbbef0c30bbd0492fbbcdf3e0bba30b7bbb9986d2bb84c236bb663c00badfa43bbab2167bba5db8c6ba4e1ae6ba4c0f55ba37939aba2ab198ba1ad415ba0c1e4aba05fa9ab9d5aae3b9a35d8fb99cb93cb9902437b985009db9844959b97d95f3b970740bb96934acb95abca0b942854cb932b118b8e1de6fb8c51d2cb8b5244fb87f2c70
  | 6, 30 => 0xc4e010bdc4c485b8c4b75dc1c4a4b80ec49b647ac4856fe9c467a9dec444ff07c4421a51c441733ec43bfc08c4128278c3da31d1c3d08adcc3cd08a0c3a8371ac38d12cec38718e3c3864415c357e8b6c320f7ddc31f4212c2f3d7e3c2ee6deac2dbc82fc2bf8b37c252acbcc245eb66c238e1ddc2125477c1d923f7c1c05db1c19ed1e3c16fcc02c13068fdc114f6e9c112b9bfc0e307f2c0dab955c0d914bec0d22502c0d1fae6c085ecb8c0734fb0c066cd23c0492408c02b3da5c01c0cb1c01633c5c00b4f31c007021ac004a3c2bfeb6912bfeb065ebfe19f1cbfd4606dbfd1519dbfbf85dbbfaf58febfa500d9bf9efc0abf79591dbf677cd8bf3c8d6f
  | 6, 31 => 0xcaafa204caac5fc0caa3edaaca88d0a5ca3be544ca1b0129c9d6ecfbc9c317a0c9a5436ac987905fc97d361dc97314a4c96dc6d1c96d1838c914afdfc8f982c7c8f05981c8e1bb57c8949e50c86d1477c8520c2bc849636fc83b106fc83a2353c833f773c8303d1ac8277e77c824bfbec80ef6cdc7fe9853c7eac2bbc7aa8e47c7a33d9ec791691ac78ba54ec777065dc762af4ec756fa31c733d069c726c5e4c719b403c63a11c1c62d303cc62476dec6174aa0c5e6a6bcc5e40ca4c5dad376c5d6c83bc5d27ceac5cba86ec5bfa65ec5aecc9bc5a10eb9c570eb6ac56d5a1fc565690ec55acfaac555a841c53bb67fc53ba72cc50e44b4c4ffdb04c4ef64f0
  | 6, 32 => 0xcfe0bd01cfc44df7cfb36c8bcf99e309cf996857cf8ec9accf8a4c08cf7af00acf785167cf73437fcf4d643bcf492fafcf39cd10cf37c7dfcf236aa1cf20ab4ecf1d0b4fcf057e36cf028f71cefba1e4cef5e85ccef53eedceca8ad7cea30211ce51b5a5ce4dcbedce49f4c9ce3209efce240600ce203e2dce180770cdf26876cdc2df21cdbdb488cd8a7836cd49a348cd342c67cd14a0efcce4d2c8ccd26376cccd4d7cccbdcb54ccaa9423cc90c7edcc81503acc7dea63cc7481eccc65948ccc2d8388cc2bafb3cc26c284cc261967cc25c419cc0cf3d2cbd8d633cb9b172ccb8cd648cb7b3062cb6b1e10cb56f506cb36eb97cb1ed0afcb196045cac45e73
  | 6, 33 => 0xd6287913d602ceb7d5c7386bd55f4066d52d49c6d5199fced51050c9d507c10ad4bc118ed4af6e71d498b9f8d4891d3ed478edd7d463e80bd45db04cd44a09d6d44058ddd439ec08d3e9b7d1d3d71f83d3d29e6ad3ad4e58d3a4204ed39e445ad3922140d37ae575d358d149d2e46544d2e23556d2d94231d2d58148d2ad1fe8d2aab521d29fc851d24f51aad245dfbfd24569e3d218f2b8d21458ffd1f173f3d1c19b09d1bee358d1b99176d192e7add1711522d169b90fd15f23dbd1577f64d13f8310d10891ced104c6bfd0e50495d0d89fb3d0a61bdcd098c201d092f33bd08351f3d07e2ffed070b7e9d0515167d039dc49d01eaf31d0012b12cff45cc6
  | 6, 34 => 0xdca0e95adc8d77f3dc4d143edbed0874dbbc5d7ddbba461edbb410f6dba82c2bdba12a6cdb97fcc7db8c6b62db657eb1db61555bdb51547ddb48d195db303c9fdb1e83a6dab8219ddab582fada8bdfaeda270f2ed9f8bd70d9f4505dd9df6eb4d9d73650d9b7ad58d997a3e9d97f8901d979ea61d97809b0d975ad84d9568233d94700ddd905dfb9d9043403d8f9ae1fd8d4a0b3d8d35c67d8ce2a51d8cbd31fd8bda17ad8a89942d8537c37d8536ba0d852b0e2d83127b8d7e95d1fd7d13fa4d7ac62bfd7a900cdd7a6bacdd7a0dbc0d79135a7d78bd81ad75358aed73a195dd7326a7cd714e24cd70e1a5bd70574bbd6c95c69d6c891d9d62a2680d628af5a
  | 6, 35 => 0xe2bdcf30e2b58752e2a9340ce2837d4be27a0903e25dc2ede25ccc7ce1e8a0f2e1ccd6d3e14a81d3e0fba812e0eb83bbe0e5a18de0dc44c2e0cc0659e0adbdf4e0a7921ae0a6e0ede0a36057e09bec66e089c0ede081f404e06e05bbe061b3a0e053340ae03dffe2e030e0aee020d30ae01420bddfe418d6df9a3c55df875863df625a0ddf5e157adf1ea0d6df139509def4de06dee40a45dec8dd2dde9ee2e2de9ad4b5de82adfede5dc3bfde3a8a9ade348b6fde26f9f0de1cd909ddfdb454ddfd62dfddde831bddb8521addb0b581dd8fc2e2dd8f6551dd6d8af9dd5822a9dd55f73fdd48179bdd38391bdd229a27dcf4c96cdcdb3feadccb243fdcbcbfbb
  | 6, 36 => 0xe919ed6ee9163b4ce8fb0e34e8ec9800e8eb3cb1e8d00f99e8c96761e891f62ae8457dafe8091579e7edacb3e7ea8010e7e5fc7be7cb4b19e7caa986e7b08ef1e79e99bce79795afe7827e65e7815bf6e74d932fe71e59cce70b32a6e6f14289e6cb6813e6c2765ee6bd360de6ae896de68def73e669969de6676291e6506356e645f105e617b25ce6135f1ee608eb82e5fb03b0e5e8686be5e6c969e5955035e58aaaece532ced6e52d0b0ae4de95fbe4c48b40e4ae2a13e49d433de46f84e7e43e36b0e432f9a3e42db610e41933b1e418a723e412e5d9e40ae089e3e6d960e3dbdd98e3be9f8ae3a302b8e36264dde35cd0e7e30a93e1e2cf7141e2c4f69e
  | 6, 37 => 0xf0d872abf0aecf5ff056f3ddf04d30c4f0474d54f03bc6c5f0119d22f00f0d44eff74a55efa84915ef74fa26ef53a478ef19a6e4eec8a9d7eea96a11ee9fcee0ee519915ee310545ee305f10ee075b1fee03d179edf21658edd570abedbecdcced9e0407ed8222bded0f7cdbed0d6f1ced06dab9ece760cfece26234ec9718a1ec945826ec9100aaec8ebc01ec8120f5ec7a4986ec6754bfec38a7d3ec224d2aec19c80fec19ac9cec16c0f4ebf3463eebee974eeba23452eb9f4f6aeb8fab93eb8a179deb6f8da8eb60b339eb2e8450eb1d780deb1a927deaf55d81ea9aeb45ea7406aeea4dc0c6ea08e47de9a8a9b5e953c2efe94f23d6e9475e4de94453a3
  | 6, 38 => 0xf6758984f66bf935f6080192f5ee6ab5f5d95b89f5d1466ef5c027ebf5bb8eaef5aa9f47f5aa73b3f5a92930f581052bf57ba1d8f55f9fe7f53684baf503d698f4fbf238f4eedce1f4e5db48f4a9f5c1f44f7aa9f416d68ef4078e9ef3f81f52f3f69e68f3e770a6f3adac55f3ad101bf39fb63af39f0860f392a409f386ff35f383db48f365579cf354282df34f8eabf34e46b2f337f4f6f322a839f2cc3d2cf2baf216f2a0a967f29851f1f2898410f27d862af27c1c4ef246ff1af21f57dcf2152fb4f2042ac4f1f0aaeff1ef7f8af1e63184f1dc9d60f1c31d2ff1a70d20f195702af189421af17ac392f174442ef16a178ff14b846ff13bc6f2f0fb1453
  | 6, 39 => 0xfb8a11d5fb705069fb69e634fb37e22dfaf51078fae1d947fad499ddfacb110cfac8fe66faa79ad1fa9e206bfa8eae6ffa8c0fccfa83057cfa7a64eefa629f43fa4df55efa4cf9fdfa40e678fa23f5bdfa1c5924f9e18f3bf9d66c4ff9c9b485f9be67b3f9a97421f99d597df991393ef969bdbef95670f4f95615d3f93e1e1ff92461a7f923c680f906e46df8f0c3f5f8d5b03ff8c3769ef88f43f9f87fd4adf870e739f86aae08f826bdbbf82262e4f812dd0cf80b90a3f7f1f2ebf7d8e8e5f7cc09e0f7a8169ff79a094ef775bc2df7665bf7f74c5bc6f734eca4f72fb610f71f39c9f71d06d6f71b206ef6f995def6ddd4a8f6dc9948f6a63601f6891439
  | 6, 40 => 0xffd7ecf4ffcad281ffb807aaff8aa1b4ff81393dff7a83e6ff5de535ff34a24cfee6da55fed83ef1fecc9ae3fec4ec02fea9f41bfe7dbbcdfe73fc25fe6d716efe52269afe43a2e8fdf660c8fdbc5955fdb91711fda9f5a5fda1a749fd6ebdc5fd31b98dfce2fbc1fcd9e891fc8fb34dfc7e2b41fc3ac6fdfc2a3ab4fbcfd930
  | 7, 0 => 0x23941d5b22bc7a4a21c3601121b621622194e8c9212ac2e4208b2880204879841facb8561f1124c81db20a241bb76bd81b52350019ba1ec419756bba18e4d82f18c9ab17175bcd9e16cbddfb166f1c2e160fcc4615f49f2e15aafbc6158fceae15118c4414f99a1c14de6d0414b23fdf13e9001e12a80b88117b9b0a115886ef1157e94c112d08c50ffda3820fdb77810dff79080d2f80320ba2fd1609e86dfb09c790d609bd6021097385df084d2848079ed67106fa6a96069e79f6069c1e6a0639a9760628cfec060909e405eddccc058fe465058847cc057ad9f905427a1e049d523e0447b54c03eda5ec0345a2390301517902ef017b023c9c4d0144182d
  | 7, 1 => 0x460f770545dc8d81456c5a9345512d7b44653e40443e8d7143aa6ef042be05b7428384d841596a6a40f974af40c3c81340a89afb407063f93fe1c5723f144ed93e98d2273e8882fa3d9e1e723d6e2c573cb8f94d3c4a71d63c08d0233bb8f7453b576e793b28c1d23afeaca03ac796933aad9414380f406737bdd50336b08dcd369b90633645a9003602a4dc35fb084335d42d943587aec633e95c013321440532dabc3132d8cb4c316976a1315a125c315275c330dc03ee30d6ffe23059e93d30521c542f9f757d2db05b7e2d7d106b2d2846762c66de412ac37c4c29af788e29116a51282fd1562823b51a27f7ce2326e19bf92616333a242e517f241a3226
  | 7, 2 => 0x6a9a7a2868f4ceb2680be3aa67d2fe1a67cd6ed1678a9d1c67243b1367219c7065eba277643bcb12638da07f638866ec637a6c02626ee82d62674b946199633c60e5074d60d0de435f507eba5ee478fb5e850c2e5e2afcce5cd99eb85c83587a5ba028a85b7628385af420615ad8f3495a6022245929e4ca5916ad9958fce16358da824558bf552d58a11c4f58808c99583c4bcf58310c38578aea2555e94f9355d9e04755c9319b55ae3e4a5580c95555659c3d54bf01675406ddd2539d73c7529090545224739150cb25784f66dc0f4ec423294e7a1c6b4d81105f4b8a6aaa4b82ce1149b826cb49ad0c0e4970cc8e49692ff549425546489a59ed47e3055c
  | 7, 3 => 0x89f567b68945e20989202c73888d80a68872538e87fdaa9c870a39e186db63a7855cdd6b84546d54843d2398838b533f8355181c823f9d0e819395d9816ad5498151f4be80538a1c804e88cc7fec20777fa40e6c7f3856a27ec1478a7df55b907dd631057d062af27c1933297bbf2c267b34c34d7a58c20d7a2ae742794e7baa791c2e5678fd1a207857196b759fbe6d758254c2756727aa74b7e80b748120a374126c6673774c1c73740099735d5bff7353b39b726164867234d19e71f6c46271d89de471c84d1a71bd70cc71992480704f9b9e7047c66a6eef96c16e9aaffb6d6cc8776d13ab906ce534486ce0611a6ccdcd166bf371d96bca2ef06b2fc32c
  | 7, 4 => 0xab087c5aab05233cab028499a8d480a0a892be35a86fb020a8640d78a848e060a7be4e76a79e3fb0a6c673b7a6972a93a58c2fe5a53a3b43a530e5ada4f920a9a4ddf391a426fadaa413b06aa3f167cea3a686d7a38c974ea2db35a4a16a22ab9fb6d0a99fa9b1759db35b619dabbec89d85706a9d84e4199d0893a99c7b86cd9befbffb9bc5e5059b6bd24e9adb565a991074b098f2bb2898cdbe3e984c2d2e983672419812195e97945ce79774e46f964cb5f7963188df9587ce5994d83cf593eaa56c92f78934920c23b390253ae58fb2ad108f977ff88f6d2d8d8eb098a68e7b60388d990ef48d4355498bf6bb2a8bf27ac28bed52b38aafbc5e8a2872cb
  | 7, 5 => 0xcf924670cf423319cef53eedced404c9cea5639bcd6708c2ccafed12cc3fac67cc33711ecb1ed0afcb17515ecaa52767ca851d4cc96dc6d1c8a932b8c8a5e75ac6644f4ec5bbd83fc5a0ab27c532dce7c50e44b4c48a553dc400a038c2e989f0c2ce5cd8c1e0c77ec066cd23bfeb6912bdcaf761bd5bebfebd1a7810bcb27791bcaa8a54bc6664ceb9c6c625b942854cb83c4765b817ab25b79f8e82b784616ab751b9acb73e4428b64a85efb61f06c8b469ededb37837a0b317d927b2fcac0fb2ce1606b1c4b535b13bedf6b0b497b9b0165ac6afab1719aed579faae223ad8adb9fa1cad1d1118ad1c22b5ad01e400ac3f49b5abc90794aba98c89ab6c1705
  | 7, 6 => 0xed387f54ec8120f5ec4c3155ec224d2aebfaccd8eb9f369feb7fc965eaf55d81ea312f18e9fccae0e9f8bff7e96d180ee9475e4de8d5bbe9e875cbbfe874b84be8457dafe78a70b2e6bc1dcde6208924e5926511e57737f9e412e5d9e36264dde34b7d3be2e6acbbe2354b11e1db9dc7e14790c3df3c9290df1b7ab2df0398c0dee86ba8deaec489de30f886ddfd62dfdd291c64dc8f392ddc466ec9dc175a6adbed0874dbe19e49db303c9fda56ce15d8de0600d88393c4d8310eedd7c2ee4fd7662388d62112c1d56ef53ad4bc95c9d4ab1eebd491179fd4683e24d3ae3228d3887c6dd37ae575d34df61bd344bad9d1e789e0d182b960d0d157b6cfc0bdb8
  | 7, 7 => 0xffba396cff78601fff45136cfd811e5cfcffa936fc9b85adfc1c99c2fbf2f866fbccc997fb710033fb6b3818fb1f86a4fae0e8cefa4cf9fdf7ccf55ef75095aff6af1dfef69f542df697b794f670dce5f5a92930f4a9f5c1f1ebed43f14d5bc6f004eaafefae6121edb8d4bb
  | 8, 0 => 0xe2354b11db303c9fd0d157b6a7be4e76a2db35a4578aea2514f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18220100800003104140042908402400280e301000220710280040038804002000c40000420c5205000242010080006028804002001440200410c9205002084090280010028814800800c602000000410000188421028000000001000000000054014402301000000000005012100c04000000c20000000000030000020080000000084000040880400001000220000080051000000e10080000208804000020040200
  | 1 => 0xc07100800500288140082182402000180e205001002010080084038814008018a402d410440301000900710280085100804000800c40351008063010020042900b5081100c0400010144020010002201a8988201808000a038814002088040200000000050000407100800c5310814000501c402000000a10000000000008010420480400648804020024406205001a220100800d1018814004200440a0034002205
  | 2 => 0x4a9a020180d10c1008c048220014602003040a2010020064902a54c0100c04000101c40a00300842052088007180800c0018814000880c40b41214403010010803102800c0038814006480c402003000a2050000405102800c1018804000200440000210c020500004031028008110080400488804020014402201a89802018080000314404006880440200314022010010a42102800c9008804000100c40200000c9101
  | 3 => 0x200040718080010018814000918a40200204802010018a0510085904304c05a26008060200104842050000001080d00c9100c04006499040b41310403010018a0310080004028800002400440ac930040301000006088080050008804000301440ac0048403010012003102800c1038814006200c40a00028062050000003080800c51208140062880402811000e301200244098080040018804000880c4020003804200
  | 4 => 0x18201100800c5210814000010820a00344062010b20062980800c121081680628146020004848205a018a0718085840028c04002418040b443040a3010b08007180800d0018816886081c602c01000a3010018805102800d0028815a0200046025530040301002006290280049120814000919240200000061050009003102b44c4100c048001014602813244030100182031028001221081400091824020042041205
  | 5 => 0x1082800c9310804000008220a0000085105000006408280101310804000001420a00000c51050010a07102800c0100804006281c402000000e105000004088080000028404000008220200204842050000042080800c1300804000001c202000004010100000600828009130080502090806024004841301488800118080004210815a2680806025110002301a018a0318090412100c04006081440a0024041205
  | 6 => 0x20a64102800c9008814000010a2020021402201001080510280000010414006800c40200204022010010a01102800d0008804004081c40a003100a2010008207102800c5018814006400c40a00000c91050002007100800000204140020804402003240e20500102051028004102881400001002020031006201000a260100800c9028814008090840a0000048105000a2051028000030441400680804020000081105
  | 7 => 0x24882800c103880400649804020031402205001882010080011028814004801c40a002140620500122031008008503880400489884020030002201001020710080085018804006498040a00204062010018a07102800410288040048804402001040e2010018a05102800c8028814006810840a00214c0205000820310080050038814006881440a003240e2010018a62100800c8210814002801c4020034484205
  | 8 => 0x6008080000310404004281440a003000a2010018a60102800c9210814006000c402003248120100102031028004101881400620044020032406205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x8140e02028180a0d068300600058200e020502406020480010030380c0c050200c0401
  | 4, 1 => 0x28082200058340a100583c1c0403008000d0380c18000200c0805
  | 5, 0 => 0x38803e1e0c0680e1d0e06c041a0380832080383430070685c2c020a8041a14080142612
  | 5, 1 => 0x48501c280389c0c0d038341215130582825058504823058342a1405888160d108380e07
  | 5, 2 => 0x188541630140341a08038bc400f108b82e0d1681c5813038ac0c150d018122a0681c521f
  | 5, 3 => 0x38e8580205884080e1c8680c38028dc16361a8345a34038cc0e07040b41a320b80c0c0b
  | 5, 4 => 0x69100c3c0310c84152081c1c40140000c071f8381a0d098347c3d138f00c090d09c163b
  | 5, 5 => 0x268b4100d1d8340c3d16930320d0383490351c82096072510c1c49039208e09068848c45
  | 5, 6 => 0x685c0c3f0694c603a290a40a10288340e072813c16281e018860d031381a0d048049409
  | 5, 7 => 0xb1281a411c81c0e0d03868104a1e9580e091a86816050583c1a520794c5009069545054
  | 5, 8 => 0x1e9201e1b1f838ba5c1816c1a062d02c5015220a01a0b0711406072c8d4b04a03040ae08
  | 5, 9 => 0x1a0a41a2b058b41a17238384e61039800e0b058341206130184e0e2d94cbe272f040903d
  | 5, 10 => 0x138e41a07150684e0d080c404620d1284e30138a01a390393c1a0d0383432070d9201a07
  | 5, 11 => 0x69904e060698c58060b8f41a0d0681c1a15158045a07048540e370681846070683c100b
  | 5, 12 => 0xd08c1a0f0702c2e0704108983a341044627058341a43038b00a670381c0e6612040ca0e
  | 5, 13 => 0x680c0c3c158dc0c533101412071a9a8360e02018980d0590c483d3482cca071d0341225
  | 5, 14 => 0x48f40e3c058f41a02058ec0e07139307407058c0406d0381c0e0f21040162101834d86b
  | 5, 15 => 0x68341a0d138345a4c0d004363d048509a0615840de0b0d81c0c0814038906e068e40e07
  | 5, 16 => 0x301c0e700d9584e07068f81a0d068c42e560481c1a02058501a070401c360705958900d
  | 5, 17 => 0x38a40a2c1401c3628038180c070703ca02e1603472070381c6a270582c1648169201a08
  | 5, 18 => 0x892850073b89c2e133b01c1a751403472083a01cc273390b4122e04034a2020687c7a71
  | 5, 19 => 0x38385c3e040340c09040b0161a0204c0e79030201a0704148600b1283440171c9e01a06
  | 5, 20 => 0x2405cf80d2d0a8f625038a0160b1c81c340d038200c531c9881c07069e8c22e158041006
  | 5, 21 => 0x392860433e8240c0f0301c6a092982c720d071287c0f2d854962a0781ce2500383c3627
  | 5, 22 => 0x3109812171292082814003c7409038b81e3b1d9fc4e3d04068963a158405a183f0381228
  | 5, 23 => 0x681c3427068200c060699c5a30068910c8506a101628068b4606e2520c2e0d1a82d040f
  | 5, 24 => 0x6840363f07220b0150d01c1a07040942e072982c1a0d2982c0e28438180e171e83c5a48
  | 5, 25 => 0x3b8fc080d260082a070709c100b14208120d031841a4c1f01c10050481c1a071c91cdc0d
  | 5, 26 => 0x11d41a071ea2c020706a38162446920620d068381a3328a31168a448606080068380a30
  | 5, 27 => 0x681c0e6e039041629038204c0d070341010040d494070223c360e058340e454101c1029
  | 5, 28 => 0x68c0402a180980e08038680e074881c400d251441090068340e1401120a63d1f81c0c4a
  | 5, 29 => 0x681cda24100a12a3a1e82c1c091e84060074a0201a0d499b4b20b0584016032d0e5245a
  | 5, 30 => 0x1681cdc1a17040a0611093c1a0b1885c1206040341096138841a011d0180e35308f8340d
  | 5, 31 => 0x4c03472070385d2e0e0a868160d1e01c60500289c0e0d12920b43d0a81c5a0e018900c88
  | 5, 32 => 0x14098669b058341a0e1d9b814280800c0e070d0e40e620683c5a1a31269325a0381c460d
  | 5, 33 => 0x4e01c340d068103407240184e07038200e33048202e0b048ac9209048b00e564a8984e15
  | 5, 34 => 0x200193c98370181a070a9145a083110c0e154e81c50172082410102b01c7e0e0381c120d
  | 5, 35 => 0x48201a0d141047e48038204e39140f81a421304010081984c4c0d1a9202a0e05a7c160d
  | 5, 36 => 0x6a807c071a8340e31140241a0d13a08340d068180c101c8fc0e07068e8720605a1c162b
  | 5, 37 => 0x521001e43068343e070781c1e4f1982c561b06a8c74a20401c2a4800835420b01054420e
  | 5, 38 => 0x68e458070481c523a258340e8b1d02c2a3f068d40e28078f808173281cc459148241607
  | 5, 39 => 0x812048a70201c2a100805c360437024040e0ba983003528e81a10270580e1a3a8a06007
  | 5, 40 => 0x3820500b0382c360d0181c4e081e2800e09292a0720d05834940b240b4ca272d1682c27
  | 5, 41 => 0xd8a41248030341a083c8fc900b048b816262614034071a81c20a92602c0e390421c1a0e
  | 5, 42 => 0x1a07
  | 6, 0 => 0x5602c7e78562741a0d5619c58ac038a01606570a154ad0693c0e44202b01aab55034ce27
  | 6, 1 => 0x5ab44eaf0593c16ad139bd64090692d3a1b072cc50522402164b1562b160af058381c2c
  | 6, 2 => 0x3b82d621a3382cce0b4e8201077070201a420b034124a378501a670582d6a0d05ad0160d
  | 6, 3 => 0x24ab0a60b042b9100b032b090ad06820f6aa162c81ab7058c04e611402d58453bab00cb6
  | 6, 4 => 0x4e838366d5d82c0e0b598c40e883389d74405c89c7eac5c0e516671203416100401c1a2c
  | 6, 5 => 0x5f2a8582906ad08277038f42c0b5e8905a274e92c7a5916035780d1e2c81e0b06a741ab4
  | 6, 6 => 0x58a00c176002c0cbf230fc1a0b5682c586f069887cac3389d620905ab8ce0806821623e
  | 6, 7 => 0x1609c3c9d1601d580d040358807338e8102c5699d869d6127430775db041c7713834ceb2
  | 6, 8 => 0x16a74de7705ab01aa05cae41a0b33a09589c37039640d058f16c1a6382d8c0b0705d8a77
  | 6, 9 => 0x4402c1008160353a1b442b0160b05b2168b9041dc1a0d592b0540d56034562916034ee0d
  | 6, 10 => 0x5ad110400382c100b4eab558bc2302012075782c16316489c16070402c16ad030217239
  | 6, 11 => 0x38b566ac0a02c580d590341c2c5b3309e6716038cecb3b82d242d032c9100e6502158b9
  | 6, 12 => 0x64b3c16b45caad800b3b82048ce5e82c1a2744034341a5911816ac378201c4c06a742ecd
  | 6, 13 => 0x682c2a080aad13a67590c0160b5b040160b562d158ac0682d100d561317ed04e838280b
  | 6, 14 => 0x56b540e9d6a02c1a08069b410d35db481ab43999d76c0592ac0ed156025580b4e824ce6d
  | 6, 15 => 0x382c1a070702c102c048384e6f072d172b3070a13a0e262ed02ac3aab51e0b5603848ad
  | 6, 16 => 0x4e8341abb0f0340e0d038344e2c3b994ce2c33ab13ab4103101a88072c9acb2139141609
  | 6, 17 => 0x68241a67058215a061702c102756ae478d7058343cbc058a95a080302c160b068781608
  | 6, 18 => 0x6c09d64773b8344e0806ae5680b14220162c1381d644833894101e058b07e0d058341c20
  | 6, 19 => 0x402cb69d6c82d720b5627480c003818203f241204e0b068b01c0d05820eeac058b01a67
  | 6, 20 => 0x582c160b070e988770b2c816db040e40e0d0a9ddb428058344eac13918480b06a201a0b
  | 6, 21 => 0x1f8d8ee885a09c0c433382c969d57038a0270690090aa562a9580956ac9b80e030848c27
  | 6, 22 => 0x3382ca0ad05ac810c12b2b01607042c452774e99d580e0381c582805ab40c2c072d87eac
  | 6, 23 => 0x6789cce0d0682c740809834ceac3381c90ac0683816160b1bd720803220eebf680344e23
  | 6, 24 => 0x41ab1beb90402dbc0d058b0160e05821580d040b0169d1401c160f5781ceedd1e82d3ab9
  | 6, 25 => 0x6949ba9d04a744e2839b108c0d37a74720605a744e0e0685d7e0907034800b1f1dc1027
  | 6, 26 => 0x5609c4eac14b74520b3bad00e7706b081a2d068b410ac05a740e0d0401c165605afc1a07
  | 6, 27 => 0x160d57e9d4402c1a0e5582568ac162c8162d5c82d92ac162b1580e29ab8102c5682016bf
  | 6, 28 => 0x68e510b16119c4e280582ca6ac139dd760d072d00ebc5904d682c5e8d41a517002c100d
  | 6, 29 => 0xdab04e0d0683416b96e82d10b906ad450093bad01a06591d564c470ad97eb61f274166f
  | 6, 30 => 0x139dc3077042b166b2068580cac142ed58085e8193c67163089088031dc1ae25f82d3a07
  | 6, 31 => 0x33b91626704019720b042741a0b1c89010270f0689e2805b8d580e3d838162e2594c103e
  | 6, 32 => 0x4f8201abf0702c4e09069dc12ac5682c16ac0d86010e5161205849562b1049d043401682
  | 6, 33 => 0x5a0972ad0581d8827058b016771d2d0104033ad016ac648908c0d0c19c162c0a82c3450
  | 6, 34 => 0x402d569d5602c1a283381816a0040b04e151602c16270f038522705ac80c67442b01a0b
  | 6, 35 => 0x309d723c5e01d04e60d89c0e0b621dc162c13ab01a08252b564240403558670419d7859
  | 6, 36 => 0x68b04e271381d720d0402c581703905102c56ac810b40583416bd128b0de0b5cac81277
  | 6, 37 => 0x68b01a3e05b9c1a483781938b2368206c7703834c20b13ab158ad0589cce271383412bf
  | 6, 38 => 0x442b1589f1602c580b05ba016bc201bc160b0383572060403416ad05ab13a0707085642c
  | 6, 39 => 0x6e838ee0d0589c1a0713a7558dd442b0ee0d03ad172883bab168e94e834da0b040381006
  | 6, 40 => 0x138f04e275c2b01a0b56890ee0d3a81dd6081a8340e0e5a0340eea6119c3c4862120ee2c
  | 6, 41 => 0x3b81c58281e8ac26bf441000e084d02c1aed0302d102c059dd880605a744606762744e4a
  | 6, 42 => 0x562b15a0b230a81ad02609d7e0b0f2e01a1406bb84e3c6e83816ce0682058b95601c60a0
  | 6, 43 => 0x1182c16400689c0e0b1a82c1ad0040b93acf779dd10bb06824162c03374acae338205c88
  | 6, 44 => 0x32a75e09d06820ceab0403484b4068241aac56ad1720d1602d64ac059dc9408568b01ab1
  | 6, 45 => 0x1381c940b5602d84b40801d3a670401dc2774e8341a090683558b413accee3d068c01a67
  | 6, 46 => 0x5834c4b4102c4160b558d442bf6802c1cbf071bc4e0d038b5620b0581de2770685c161e
  | 6, 47 => 0x13b741ae3443101c430982c0e552009c1677792b06009070c08c39068e48c2d37834160b
  | 6, 48 => 0xf834160b55a755a3d5c3d01a6d04bccee2c142b4b2275699d720b04820ceab058353a0b
  | 6, 49 => 0x38396409070b172675c2acce0b0583578350982c12ac06ae4580e05ab01a677a82d660b
  | 6, 50 => 0x6bd8403d0682c3428041201e883b89c801e05a741a0d032740c0b592d8ee080405ceeb2
  | 6, 51 => 0x5bdc1627120b0cea006ab01aad5a02d580d50821560b5e9dc580b06ab01c060589d6c77
  | 6, 52 => 0x441201a2705ab1885606834160b56ab01a6f06accceac0b8242a2c0402d580b20ab0123a
  | 6, 53 => 0x202b058e35f99c50441319c1a67068388c776803410285a2b416063b8341a50068201646
  | 6, 54 => 0x7cab00e4b579dd58ac142b1f0b26482cee4a1310c160b252fc10ab6803430085cac80e1e
  | 6, 55 => 0x5c82d680b06ab17227590c1ba0b612ec1a0b4e8ac0efa56034820d1382016b90401ca62c
  | 6, 56 => 0x58340e3a038341a310303850094102c10e3039bc12ad0583416dd4e024966703034a40b
  | 6, 57 => 0x162b01aa006ab13a085c89c1a1a0493c4c9d13bf00e0b562b082b27d834ee77038349e09
  | 6, 58 => 0x5a0204e2c0589c807771a209c0d0683588271594d1008069dc4e3a55b10160b05bf41027
  | 6, 59 => 0x5602c8c0b5c8c5760d05ab57626162b1581e03a801c270d8b0164c0582176bf5902c801b
  | 6, 60 => 0x582d3a255602c56070d8901a8805820ee0b04034162713834b23a040187c08588204e0b
  | 6, 61 => 0x599c16c45c82c1a77040b830771609d6875058341008058b0ce2806834500e06820ee27
  | 6, 62 => 0x5a200e9d6e8344e40138a1721f06af6004a230240e4a138b01aff5609d660835ab1fc17
  | 6, 63 => 0x4403410220682410070397158885619c60300402c8c0d0382d0427059dd560603838800b
  | 6, 64 => 0x5ab5626f4409d660b44ad9b6ac0583510675c2b4160805a74542406aac4e0d80a74ce0e
  | 6, 65 => 0x82b010465602c1a0b56ae4de0b03c08ce35560d5102306ad020086002d760906818daab
  | 6, 66 => 0x58b03c0d5901c100d0701c1208168341a271f99c8c082089c3c2759890ce2c3b9dc1103
  | 6, 67 => 0x33ab02c0d042cc16080402c109d560b816070582c1008068f41ab21e879ba9d040b1560d
  | 6, 68 => 0x172ac101413818283c3bac8eebc5609d622a0b99da00b0b82066bb0f0fc1ab9560981c67
  | 6, 69 => 0x582cd21e56834161e6489c560b06821b4275601d580b5a038160e56ac4ee4c36aad6828
  | 6, 70 => 0x562b04eb833acd662c06834ee0613ae0580b16038167544100500b290381a67048258046
  | 6, 71 => 0x4194721a06ae15a8806ab01651622b562ac1082c1a7d038341aac05904ee2c188360843
  | 6, 72 => 0x440205627272b0583d10a200ed0040188a0d06ae4780f0409cee2706ab188880410d1c46
  | 6, 73 => 0x3bab1580b2090494074406c86bf042d01ab4102b0580b041dc2a070381c1a0b0682c1a29
  | 6, 74 => 0x82ab016b90399d3a2c0702050061089dc888070b0160f2302172b90682c16ad338e45862
  | 6, 75 => 0x563f84c07560981e2706aad580d0414ca6062181d640b13a7572ac1803556077182c340e
  | 6, 76 => 0x158341cac13ab010075c81c1c0b0589c58ac03ab1560906ac8acaf048c04e6e0a8340c2c
  | 6, 77 => 0x782c466f33ab0160805a7568ac05834b808058195827338355a1a04068102c058ac1a07
  | 6, 78 => 0x702c1706561dd641505834620e068c4ce8806901620b05ab05c40562e15ac006834acc4
  | 6, 79 => 0x613841a0d33940160d070213a0933c1d582c4402c16ac09ab17206059184e480682ca027
  | 6, 80 => 0x33984ee084e82e1267058b0160b03a755827033ec1a9d0402110b4441bc1c0859834dd08
  | 7, 0 => 0x582c580d1382c4e0b1609d109d1389d70ac1602e150a138b0580b6002c160d1382d5827
  | 7, 1 => 0x59dd7e9d6809c100b05ab458774e82c16773b82c4e9d379bd66b31609c4ead5589c1677
  | 7, 2 => 0x5ae44ec20582c3c675e0381c2716020580b0689c4e0b0582c16b91609d726f13ab4580b
  | 7, 3 => 0x442d04e275609d5a27071dd682713b083c274402c4e270402c582713ae43c0b1609d780b
  | 7, 4 => 0x56ab5709d1602c582713ab058773b834169d37b7458d05602c4e275e89c580b5a02d760d
  | 7, 5 => 0x1642c8c2c0589c16275599c16dd0689d800b13ac4589d0582c16dd13a204e270589c5827
  | 7, 6 => 0x4e89d72671389d680858ac9720b8582d62bf13b404e0b3382d5a67072fda00b138b04eb1
  | 7, 7 => 0x2302c80ac56308582c163741a271609d580b13ab4162c1382c8077590201b0a4442c4ead
  | 7, 8 => 0x68b1684613ae5760b13a204e276eb75782c5dab016401389c582c1602c1c0b560b04e2c
  | 7, 9 => 0x1602c16b8138b0ce67160211027139181ab15882c1ab85a0b058671389c161e5e82c5808
  | 7, 10 => 0x16034580b1382d64b21602d3aab600b15aad3389d560b0582c162c0742c4f0b2319d100b
  | 7, 11 => 0x68035680b162c8170a13a74582c05ab04e27202b1580b5602c4e40204281627058b05808
  | 7, 12 => 0x230b04e2c042ecde0b05acc4e0b16039842706ae44e775e82c4e0b1602d850a37acc4ebf
  | 7, 13 => 0x5c2e5802c042d058b90682c58ad162f4162c442f168773399c4e8837acc4e0b16034ee46
  | 7, 14 => 0x300160b058204eb35e09c80271389c160d0682c16bb05ad04e2c858343cbd
  | 8, 0 => 0x271389c582c1609c4e2c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_624 : ∀ i, 624 ≤ i → i < 626 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 624 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 626 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 z5_576) (range_split z5_592 (range_split z5_608 z5_624))))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1112 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 331 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 331 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (9269112418505244735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128951__k11_aux

theorem PEqualNP.Outside.V_meta_128951__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9269112418505244735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9269112418505244735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128951__k11_aux.upper, PEqualNP.Outside.V_meta_128951__k11_aux.lower⟩
