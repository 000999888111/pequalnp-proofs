import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130143__k11_aux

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

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000ccc0c000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcfffcfffc000c000cfffcfffc000c000cfffcfffc000c000cfffcfffc000c000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0c0ffffc0c00000c0c0ffffc0c00000c0c0ffffc0c00000c0c0ffffc0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00ffffcc000000cc00ffffcc000000cc00ffffcc000000cc00ffffcc000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x4440400044404000444040004440400044404000444040004440400044404000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x477f477f40004000477f477f40004000477f477f40004000477f477f40004000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x40407f7f4040000040407f7f4040000040407f7f4040000040407f7f40400000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccc0cfffccc0c000ccc0cfffccc0c000ccc0cfffccc0c000ccc0cfffccc0c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x440077ff44000000440077ff44000000440077ff44000000440077ff44000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x4440477f444040004440477f444040004440477f444040004440477f44404000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (18, 22), (18, 26), (20, 22), (24, 26), (28, 30)]
def r1sG : List Nat := [6, 6, 10, 10, 12, 18, 18, 20, 24, 28]
def r2sG : List Nat := [14, 22, 14, 26, 14, 22, 26, 22, 26, 30]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [11021189781006]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831ca4c6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfab5dadfff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 36), (6, 14), (6, 38), (8, 40), (10, 14), (10, 42), (12, 14), (44, 36), (44, 40), (44, 46)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 8, 10, 10, 12, 44, 44, 44]
def r2sG : List Nat := [32, 34, 36, 14, 38, 40, 14, 42, 14, 36, 40, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [48568230486048]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x89eeec83
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550000005500a0a00000a0a155540000000280000002800444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0f1ce00f000da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xde8b5ceb79489da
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 36), (6, 22), (6, 38), (18, 22), (20, 22), (48, 32), (50, 34), (52, 36), (50, 54), (52, 54)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 18, 20, 48, 50, 52, 50, 52]
def r2sG : List Nat := [32, 34, 36, 22, 38, 22, 22, 32, 34, 36, 54, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55191170719776]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd56c442
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050005000508800880088008954015400000002a8000002a800040004000400040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa5c53af80fe0018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7cd7af97c68c78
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_58 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

namespace S_31
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (10, 14), (10, 26), (12, 14), (15, 14), (18, 22), (18, 26), (20, 22), (23, 22), (24, 26), (27, 26), (28, 30), (31, 30)]
def r1sG : List Nat := [6, 6, 10, 10, 12, 15, 18, 18, 20, 23, 24, 27, 28, 31]
def r2sG : List Nat := [14, 22, 14, 26, 14, 14, 22, 26, 22, 22, 26, 26, 30, 30]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [11021189781006]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9f89c0321cfd2973
  | 5, 0 => 0x92b4184b6f4ea54c599be9b2
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0fffff0000ff00ff00bbbbbbbbf0f0f0f0cccc0000cc00cc00aaaaaaaa
  | 0, 1 => 0x33333333cccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6534432104
  | 5, 0, 0 => 0x653095538205658075
  | 6, 0, 0 => 0x653805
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
  | 0, 0 => 0x3333fc0f0f3f30ccceac0a0b2a20
  | 0, 1 => 0x5442aef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3223fcaf2f4000cddffcaf2f4000
  | 0, 1 => 0x3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7dae4e1220b0149c1f16380d14e17f6b0ab33ff3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (3, 35), (4, 36), (5, 37), (6, 14), (6, 38), (8, 40), (9, 41), (10, 14), (10, 42), (12, 14), (15, 14), (39, 35), (43, 35), (44, 36), (39, 37), (45, 37), (39, 38), (44, 40), (43, 41), (45, 41), (43, 42), (44, 46), (47, 46)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 6, 6, 8, 9, 10, 10, 12, 15, 39, 43, 44, 39, 45, 39, 44, 43, 45, 43, 44, 47]
def r2sG : List Nat := [32, 33, 34, 35, 36, 37, 14, 38, 40, 41, 14, 42, 14, 14, 35, 35, 36, 37, 37, 38, 40, 41, 41, 42, 46, 46]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [51879700602912]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 45
  | 5 => 284
  | 6 => 270
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7e6674b23d70dedfed580e386cf537b80cbf2de12c10df046bd765ff5b4404de7acebd891a181400b9eb2b9a39d9c746b9b8d5f81991fb3568b466632840429377fd1f9f37d2db41f7182d48f6965663063f71f876127a54d60a7e92c5f2c2f515611b9f052625df251a9568a503827224f8a1f474a10a53243e1888042b7db1940eb394a3e4638303b88a3842fdc62012e1303e52a1f418f2814c8c525d67515211b6bfa1c9ad3de12d5e0c01049e681
  | 5, 0 => 0x25b0f9f024fa537424e59174241c68ee23b08f0e2325b50022616193222f341021cebffc21c56768215843ac205ddc191f1816751f15fa291e2cc11c1e0a5f821d8e9c481d4209d41c8009fc1c3786351c25ddd21c2349891a720e0c1a53dce419fcdcbd19a50bc118fcc35f18dd5d53183d1b9217fd4681172f4eda171b592b16cf8eec16b4c83a165fe77315d6ddb415c66ccc15aa106a153a3d9b14ef6d5d13f7efef137fdc2e1265ac171261b5ef11fb318c11250e640f8615460f49110e0e10540d0c678d7c0c11e55d0b871e880a350da908eed5630850adef082aaf9107adea4006f6f79206cf3b060633712f062fa1d1056b85070482daa604048be2
  | 5, 1 => 0x565e0ced534354f75309da0c52625df2500522014f0665304e7e3d654cf6d8ee4bfc22cd4ac213184a24966349b63bc44902df0648dd25c248bdf19b48410dbe48383e574617139e45bf42a24558234c4557fea745125aeb44bb41d644363c4043dad8c942610c214213ce15412f33e140e0f7a040ad272b408aa5904050c54d402f42193e8f28b53e310b0b3cdf32003c16750c3ba04c273a9251ee382fcbe43764ef8c371896cc36fb28fc36e4258f36dcd79e35d6d9e135a2d593359cf99e353124fa34c0bed334895f30308ecb702feb7fd12ea01bea2bf6e8582a1e13e329ad6990296e75f428bc1549284267f7282fbf582776482926d630c92632d0dd
  | 5, 2 => 0x7f7644f67da9a3277d3d64517ce331f27c5490267bde9db27b86ccb67b25ac1a79afeae179aaad7778ec093c78b5aef6785a4b7f78470d6176397b3875d782a174ee791c74b2041f744376e47357f0e97344437f72d6345c724116657167d63b713e2e74705073217026a4b66f84350c6f7d0a036f130c416ec688d96e01e3476daa3beb6d45504e6ce020e06c6afc2e6b6a5fa76aa67e026a51b0296a3bd29b688b6ab86813567f67d2b18066867d1f665f90e96437be476313009961df72e560df8e6f5fa859045f9de47a5f40a30b5d1545325b3c64285ab8edb05a6b8fb25a51b82559ba30df5983f2985958a1c15900d0c5573bf77357063b51568698f8
  | 5, 3 => 0xc642e79cc6197f3cc5245a88c444ff07c44398a1c10df046c0734fb0bc9aaea5bc5c9e7bbb7766eeb9f448fab6efb193b51efc35b4caa61db4927d59b45d886fb399b948b1ef0574b19a4efcaf424680ad675019ac3be5e4ab8006afab24b559a9415110a8446f49a79633a7a674ab1fa617fd35a4cfe5d7a3ae2370a2dc54419e105a449de60f2a9cc5f8c49cb1171b9c2757e19bea992e9bb53fb49b4dea5b9a420a7798fa57c1982961c093c45f899136cd7f8e31abb18d7e08278c322c8f8c0fe4ea8bbd31948bb319d68acedbdd8a92b5e18a2428ec89cc57f086d32491861a0b15859250038471ff20821294d181b4667c7fec20777fad61757fa6dc4d
  | 5, 4 => 0xfdcc5a23fb01744bfa34c9d2f9be67b3f903b738f080e746ef0a9c04e9263a57e8f98cfde7bb38bee547c4e6e43552a9e1be5abce11515cfe00f53a0dd076d0fd9d68b4cd98186fad975ad84d87e5327d6413f02d5de1d33cfd82637ceca8ad7cec1e1d5cb2a5184cae039dfc804d00f
  | 6, 0 => 0x2c66de412c4a52472ac37c4c2a8e380129ce8d8628b930c127ff330126cd203e23941d5b237793bd228b45be2261619321c36011204879841facb8561f7033c91db20a241bd883b61bb76bd81a35c4a819fcdcbd19e066be18d172881825760717fa5bd4176629e41720d1bf16b4c83a15d6ddb414bc681a14abc546140214ae13cdd30613a6f857137fdc2e12a2c9fe12550207117b9b0a115886ef112d08c50ffda3820f49110e0e7023560d8eb3d30bf0396e0bde243f09e86dfb09dfeacd09c790d609bd6021097b227806a6168f06619de20641460f0628cfec058fe465058847cc05616d1d05427a1e053fdb7b0514ee4f04e478040352024a023c9c4d
  | 6, 1 => 0x573077e956115ce05580c95555659c3d53e31fd3532edde450d3c35450ae33c75014fdb04f45f8dd4f36a8fa4dccdb544d8837c64cf6d8ee4c7768a74b8a6aaa4ab32bdd4a9c29114a4e5b5d49ad0c0e499cf9b34970cc8e4617139e460f770545dc8d8145812a0a44e9196e43aa6ef042be05b740f974af3f84ea353f42ac8c3eeadb903c6da0a33c08d0233b576e793b388eb53b28c1d23adc66a73aad94143aac697b37bfde283752c90a374878f837397a4e36fb28fc36b08dcd3645a9003602a4dc35ad773a348c761633ec86d53321440532acd74431b9e72c315a125c30db267130d6ffe2302f8ce22feb7fd12f9f757d2ece6e812d532f8b2ca0dbd5
  | 6, 2 => 0x897d8e1687659d58870a39e186e3004085a5f07885925003855cdd6b823f9d0e819f81f98151f4be7ffebd7f7fec20777f841ff87f3856a27f1f75fe7df55b907df175d97dd7502b7cf4cfdc7cb1d1a97bde9db27b86ccb67a2ae7427a0fba2a794e7baa77c0b9cb759fbe6d756727aa752a9aed744376e47436c2fc735d5bff71f6c462719924807167d63b6eef96c16e9aaffb6dfce96c6d13ab906cee0d7a6ce020e06c512b576bca2ef06b6a5fa76b4aab856a6fe817697534116832be5967cd6ed167243b1367219c7066e558d1662cdfd165d0755f643bcb1260e5074d604338f95f8491825ec168625cb65ad25ba028a85ac8c95f57fad7e1578aea25
  | 6, 3 => 0xd70574bbd4683e24d3ae3228d37ae575d2ad1fe8cfd813ffcfc0bdb8cec1e1d5cc33711ecaf0158ec6197f3cc1d923f7c13068fdbfbf85dbbdcaf761bcaa8a54bc9aaea5bb9986d2b9c6c625b98a0a69b912fa03b7640795b37fd439b317d927b2fcac0fb0b497b9b0165ac6ae223ad8ac515e29ab6c1705a91e7c5ba892be35a8640d78a848e060a7a8cba9a617fd35a426fadaa3ae2370a3a686d7a34b2360a145a79a9ffac4cb9dfb7ec59db35b619d0893a998fa57c198f2bb2898c5d9dc96ac916194d83cf5915af28d9001bed48f977ff88f6d2d8d8ebfa1028e8afcb88db76d598d9cd6c78d7de1dc8bf6bb2a8bed52b38a37eba78a2428ec89bd03a7
  | 6, 4 => 0xfdcc5a23fd31b98df365579ceb7fc965e7bb38bee4de95fbe35cd0e7e1c070afe007b707de5a4849dd60eb97dd076d0fda8bdfaed975ad84
  | 7, 0 => 0xdb303c9fd975ad84d37ae575d0d157b6cec1e1d5bcaa8a548151f4be7f3856a27bde9db26bca2ef067219c70578aea25499cf9b33f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058fe465058847cc05616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500005555f8000000f800c0c00000c0c0aaaa0000aaaaffff00000000ff000000ff00f0f00000f0f0999900009999
  | 0, 1 => 0xf5f00000f5ff0000000f000cccc0000ccccaaa00000aa0003ff000003ff3c3c00003c3c888800008888fc000000fc00
  | 0, 2 => 0xffffccc00000c0c0333f0000333faa550000aa55aaa00000aaa0333300003333a8a80000a8a8aa000000aa00
  | 0, 3 => 0xc8c80000c8c8a0a00000a0a00f0f0000f0f0f0c00000f000ccc00000ccc00fff00000ffff0c00000f0c0cc000000cc00
  | 0, 4 => 0xfc000000cc00a8a00000a8a0f0f000000f0ff00f0000f00f0ff000000ff0888000008880f0a00000f0a0fa000000fa00
  | 0, 5 => 0xcccc00003333cc800000cc80555f0000555f33330000ccccc3c30000c3c3aaaa000055553f3f00003f3fffff0000f000
  | 0, 6 => 0xf0f00000c0c04444000044440f0f00000f0fff050000ff05fccc0000fcccf0f00000f3f3ffcc0000ffcc33ff000033ff
  | 0, 7 => 0xffc00000ffc0ffff0000cccccccc0000000000ff000000ffffaa0000ffaaaa880000aa88555500005500fff00000fff0
  | 0, 8 => 0xfffffff0000aaaaaaaa00000000cccc0000cfcfffff0000f0f0f0f000000000f0f30000f0f3cccc0000cc88
  | 0, 9 => 0xaaaa0000ffff00000000aaaacc880000cc88fcfc00000000f0f00000f000cccc0000cc00fe000000fe00aaaa0000aa00
  | 0, 10 => 0x3737000037375550000055503333000033ffff000000c000000f0000000faaaa00008888fcfc0000fcfcbbbb0000bbbb
  | 0, 11 => 0x303000003030aaaa0000afafff000000cc000fff00000000ffff0000ff00ff0000000000baba0000baba777700007777
  | 0, 12 => 0x8a8a00008a8a0f3f00000f3feaea0000eaeaffff00000f0f0f0f00000000bbbb0000aaaafff00000f0f000ff0000ffff
  | 0, 13 => 0xcccc0000c0c033330000ffff333000003330ccdd0000ccddcccc0000ffff00000000ccccaaaa0000a0a0f0000000ffff
  | 0, 14 => 0xff00000fffcccc0000c000cc880000cc00888800008080fc000000f000f3f30000f3f3cfcf0000cfcfff000000f000
  | 0, 15 => 0xffa00000ffa03322000033220f0f00000f00050500000505f0c00000c0c0ff000000fa00000000003333f0800000f080
  | 1, 0 => 0x30300000303fcfc0000f0f0cccc0000ccc000ff000033fff0f00000f0c0faaa0000faaaeeee0000eeee0c0c00000c0c
  | 1, 1 => 0xffff0000cc00fafa0000fafaaaff0000aaff00aa000000aa554400005544cccf0000cccfff880000ff88aabb0000aabb
  | 1, 2 => 0xcccc0000eeee0f0f00000c0cff000000ee00ffff00003333333300000000aaaa0000bbbbfff000000000333300003300
  | 1, 3 => 0xf0f00000ffff00000000f0f0ffff0000c0c0f0a00000f000000000005555000000000f0faaaf0000aaaf00fa000000fa
  | 1, 4 => 0xf0ff0000f0ff00f0000000f000fc000000fcaaaa0000a000ffc00000ff00ff000000ff0ffcfc0000cccc111100001111
  | 1, 5 => 0xc8880000c88888880000aaaaf0f00000fafa555500004444ffff0000c000e0e00000e0e0ccc80000ccc8222200002222
  | 1, 6 => 0xfcf00000fcf0ff000000ffffff000000aa00f8f80000f8f8cccc00008888ffff0000eeeefefe0000fefec0000000c000
  | 1, 7 => 0xff00ffff0000fcfc003300000033eeaa0000eeaa00ff00000000ff330000ff33fafa0000aaaaccff0000ccff
  | 1, 8 => 0xffaa0000ff00330000003300afaf0000afafffff0000a0a0eeee0000aaaafffc0000fffcffcc0000ff000a0a00000a0a
  | 1, 9 => 0xfffa0000fffaeecc0000eecceeee0000ccccff0f0000ff0f555500000000ffcc0000ccccffff000000ff005500000055
  | 1, 10 => 0xffaa00000000ffff0000ffaaeeee000000000f0f0000ffffffff0000888855000000550000cc000000ccc0c000000000
  | 1, 11 => 0xf00000000000ffff0000fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x31c18044031b041a4191804174030e16044030e0415403010d144030e13124030805114030d100f4030e0d0c40305040b40302040a4030605094030805074030605044030201004
  | 4, 0, 1 => 0x280e1b0440e0d13174030e1b074030d131a4032705044030e0d26402250d04403240d044030d04234030e1b2240308050940e1b04174210d1017403080504403201f1e4020d041d4
  | 4, 0, 2 => 0x2012f044030e2e044030e0d2d4280e0d134030e1b0940201042c4030e1b044030e1b13403022b04402010d2a4030804294030e0d22403201e124
  | 5, 0, 0 => 0x3e013d043c5033b0d103550302011b0950302190d3a50302010d39503380d041a50302370d095030e180504503020d363550334010d0450333011804503200104125030201051150302320d0450302011f1e503310104305
  | 5, 0, 1 => 0x302014a4850302190d0450349010d0452802010d04503080d0504503020d4835502010d0447546020145125030201440454302420d0450302410d04502010d3617503020140045033f01180450d04353c17503020412355
  | 5, 0, 2 => 0x30209123550302010d5650302010455503020d040f50354010d04503020805045030e0d045350302370d525020104121750251050417503020d5035502010d4f4e5033b014d10503024c0504503024b0d0753b010d10175
  | 5, 0, 3 => 0x302010d5e50302190d09503010d483c52802010d09502010d501750302012e045035d010d04502010d045c55b5a01041254302420d0950302010d59502010d481750302010558503020104575035105043c5380e0d04175
  | 5, 0, 4 => 0x30201691250201680d04503020d6735503020d046650302011f0450302016509564020d046353e02373d0450302016212503610e0d0455b010d04605020109121755b5a010d48528024b0d0450302200d1e5030201095f5
  | 5, 0, 5 => 0x35a0118095030271093550302011f0950370016f0453e0201046e5030d07353c50302370412503010e0d135030201046d5020d0735175030201050950302016c04502016b046a5030218093553e02013d07503080d04355
  | 5, 0, 6 => 0x3010d047750302010712503025105075033f0e0d0450302214d045030118093c52802017604502210d04175035a210d04503380e1b045030201750450302016f7450373010d045030272045f50201180917508010d04175
  | 5, 0, 7 => 0x28020104125037f0e0d045030201047e50003080504403026f0435503700d0435503020d047d503024b0d04503020d1e7c503027b0d04503380e0d075037a010d0450302013d36502013d0479503210d043c50302780d045
  | 5, 0, 8 => 0x302830d0450382010d1050302810935503016f043c50003200d1e403024b0d09502016f0417528380e0d0450302013d50570010d0417503025012355030201111250302510511503021904125030271048050302780d095
  | 5, 0, 9 => 0x35a014a0450302018a045020d04351750308010d0753e02013d0450389011804502018109175030201760450302010d8850302050487546020d4535503028605045030201850450201501217503010d0484503020159125
  | 5, 0, 10 => 0x370010d6955b5a0d043550302010d36503910e0d045030201049058f5a010d04503020158125030d04353c543024b0d0450302210d07503028e1e125030219180450370420d04503010d8d8c50302010d8b503024d04355
  | 5, 0, 11 => 0x30201160450302010415503014d043c50395010d04503380e0d1350302010412503025105045020d09351753e02013d095940201049350389011809502014d04175035a014d045030201131250302010d9255b5a014a045
  | 5, 0, 12 => 0x2420d049a50302010d9953e02013d52503020e1b04503010d0498503020109125030251050950302016f075030201092950302010d505030e0d1b045020197041750302210d10503380e0d045030d09353c503020d04965
  | 5, 0, 13 => 0x3020109a050302011b225029f0d049e503370d043c50302015212502011b04175030201500959d02013d04503029c0d04503020d0735502370d041754370420d04503021b0435503380e0d09503024b0412502010d459b5
  | 5, 0, 14 => 0x285a010d045030412353c50302015093503a3010d0450204123517503020d113555b5a010d0750302017109528020d0435503a2010d0450302a105045033119180450302210d0450302014d07502010d0717503010e18095
  | 5, 0, 15 => 0x30e0d041350302015012503020d5835503020150a850302370d07500030e1b04403380e041250302016f04503a70d04a6503010d113c5038e200d1e502010d1117503010d04a55030201361252802010da450302210d095
  | 5, 1, 0 => 0x302010dac5035d370d0452802010d07503020d09355ab02010d0450302071235502010d04175030201aa095030201a904502010d1317502010d581750302373d04503020d0435503020d133550302016f0950302011b075
  | 5, 1, 1 => 0x302011b04500030e0d1340302011b13502010d52175030201b0095030201af04503020d523550302010d62502010dae17502010d0917502ad0d0417502010712175
  | 6, 0, 0 => 0x33b010d043c60302010d073660302010d071263e0302010d076033b02014d046033102010d0760302010db3046000302010d0750302010e0d046430302010d04602016b0d041763b02010d04176b20302010d046033b5a010d0460302b1010d0460302010504096
  | 6, 0, 1 => 0x302010e0d096430302010d096004302420d04503020d043517602010d04176a6b602010d0417603020104071263e0302013d0460302b5010d04600030204123554603010d043c65b4302010d0460302010d0435603025101041264602010d041760302b4010d046
  | 6, 0, 2 => 0x301b80d043c603020104125f6030201041e1260302010d0935600020104121750302010d04796000302010d1150302b4010d0960302b7010d046033102190d0460302010d04a66000302190d045002802010d0450302810d043560302010d8d0460302013d04126
  | 6, 0, 3 => 0x30201420d0460302013d180460302010d049360302010d04bd65b03020104126030201bc0d0460302010d04bb603ba0201041260302010d049b63e035d010d046038e20010d04600035d010d0450302010d180760302b9010d0460302010d4f0460201810d04176
  | 6, 0, 4 => 0x460302010d07603c202010d04603c102010d046940302010412603020d0435c060302010d04806000302010d585033b02010d076033102010d3a60302010d04bf65b0302010d486000302011f0450003028e0d1e53e02010d3d046be0302010d0460302010504126
  | 6, 0, 5 => 0x302510d050463e0302010d046033102010d046000302010d0450302010d0429603020d04353c6038e010d043c60302010d04c66030201420d096000302010d13503020dc504356c40302010d046030201370d0460003020105095030201c30d04603025a0d04356
  | 6, 0, 6 => 0x3e0302010d09603c702010d046033102010d0960338020e0d046000302010d0950302010d0717600030201071250302010e0412602010d043c176035a010d043c6030201180504602010d04174e6033b02010d106025a010d041760302010d043660302010d04126
  | 6, 0, 7 => 0x302010d04536030201813d04603020104451260302010409126030201190d0460302010d04a060302010d50046430201420d0460338020d04356c90302010d0460302010d04c86030282010d0460302010d091260003024b0d0450302010412356030201810d076
  | 6, 0, 8 => 0x3024c010d0460302016b0d046033b02010d04603020d3d04356036102010d0460302010d1809603020d04073560302010d07cb6030201710d04603ca02010d0460302510d043563e0302010d526000302010d5253802010d0417603010e0d180460302010d18046
  | 6, 0, 9 => 0x302010d073c602010d3d0417600030d04353c502010d040717603020d041e3560351010d043c603025a010d076030201420412600020d04351759d0302010d046460302010d046003e02013d045030201041293603cc020d043560251010d0417603020e0d041e6
  | 6, 0, 10 => 0x302010d049a65b0302014a0463e030201041265b03020d0435600030201041250003025105045460302010d456460302010d09602010d041e176030233010d04603020d0410356033b02010d096030201cd0d046000302010d3650302010d046a603b602010d046
  | 6, 0, 11 => 0x302010d501265b02010d041765b035a010d046033802010d076430370010d046000302010d505030270010d046000302010d485030201ce0d046030201810d0460302010d6f0460003380e0d04503020d05043560302010d04176033802011b0460302010412a86
  | 6, 0, 12 => 0x302010d04cb603310201180460302015004126037f02010d046030201810d096030220010d04603010d05043c60302010d041a603020d0435636030201aa0d0460302010d091760302010dd00465b03010d043c602010d0504176000302010912503cf02010d046
  | 6, 0, 13 => 0x3020d044535603020d0409356033b020104126000302210d0450302010d046e60002010d0717502010e0d04176035a010e0d046030272010d0460302420d050460302010d4d0460302010d3d07603010d043cd160003020d0735503020e0d0435602010d04179e6
  | 6, 0, 14 => 0x302016f045280302010d04603010d043ca66d60302010d046033802010d136d30302010d0965b0302010d07602010d044517602010d0409176030201d50d046039102010d0460302010db004646030201041260302010d04d46d30302010d0460302010d07d26
  | 6, 0, 15 => 0x3cc02010d046004602010d45503d702010d0460302010d3d04603020d04123563e03020d043560302010e0d0760003020d043550003020181095033802010d096000302015012503020181041260302010d1b046030201041217602010d4f04176033802010d046
  | 6, 1, 0 => 0x302011b0450338020104126940302010d046030201d90d0460002010d09175d80302010d0466403020d043560302010d3d0962802010e0d0460302010d04d2602010d04121760003020d093553e02010d041760002010d04175
  | 7, 0, 0 => 0x3020104125460302010d046033b02010d0460302010d18046000302010d0950302010d041263e0302010d046033102010d046000302010d045030201420d0460302010d044560302010d040960302010d04356000302010d0750302010e0d046430302010d046
  | 7, 0, 1 => 0x302010d041e60002010d041750302010d3d0460302010d040760003020d04355033802010d046030201810d0460302010d04176
  | 8, 0, 0 => 0x302010d045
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
  | 0, 0 => 0x4447757f5b0008298302eee22afff0003f5bf00d7dc3c3bbf119
  | 0, 1 => 0x2823f7f553000aabb332eee2000290ffdf59c3caab8023f5bc00
  | 0, 2 => 0xfffeaae0c05544cfee4a2d5bbb8881551333bbb80a2e4a200
  | 0, 3 => 0xaab83224e6020282c3c35f7000aabb300aacfffd7dc302a0ac00
  | 0, 4 => 0xfd6b002eee020d7d3c3f55300f2ab3fc2aae000d7dc083f5b200
  | 0, 5 => 0xaab4cceaaec00444777d552ccc8298f0eeeddd57d67cfffff000
  | 0, 6 => 0xd7d8300000cc42823c3ff5bf05ffff3335f73f3fffff315f53ff
  | 0, 7 => 0xfffff03ffecccaab00000a40ffffffcaaeee2084447403fffff0
  | 0, 8 => 0x3fffffe22abbb0002aaefcffffc3c35f4000d7dc3ceaaec08
  | 0, 9 => 0xbbbfffc00222aaabb023ffc000d7dc002aaec00fd6f802eee200
  | 0, 10 => 0x5547cdd111dd05544ffff5a000000003eeee008ffff3f3fff33b
  | 0, 11 => 0x55440c2eeef2ffd6b000aac000ffffc03f58000fffc8e9551ff7
  | 0, 12 => 0xaab8828a08f3fbbb8babffcf0f2820003ffe22afffc3c00a7fff
  | 0, 13 => 0xaab8301553fff5544cc2aaecddaabfffc002cccbbb8083553fff
  | 0, 14 => 0x293ffeaae000aabb002aae000fd6c0035f73f3aabbf3ff5b000
  | 0, 15 => 0xffffc815513222823c00000d05d7d8303f5b2000004ccf5f7000
  | 1, 0 => 0xc0ffff0f0aabb3000a53ffd7dc303fff22abbbbbb8a08c0c
  | 1, 1 => 0xfffb003fff2fabbb8bfc0a402a4447712aaeccfffffc22eee23b
  | 1, 2 => 0xaabbbb8a08c0cfd6b803ffd3335540002eef33bfff0001551300
  | 1, 3 => 0xd7dfffc0030f0fff83035f70000007754000f0fbbb88bc0a40fa
  | 1, 4 => 0xd7dc3fc0a40f002903f2eee000ffffc03f5bf0ffffb331111111
  | 1, 5 => 0xaab8022aae22ad7dcbe9110cc4fff80024e60e0aabb320440222
  | 1, 6 => 0xffff3c3f5bffffd68803fff0f8aab8023ffeeeeffffbfa002000
  | 1, 7 => 0xfc03fffcfc00000ceeeee2a0290003f5bf33fff88aaaaecff
  | 1, 8 => 0xffffc01551300bbbbcbfffe020bbb88abfffffcffffc00a0820a
  | 1, 9 => 0xfffffeaeeeeccbbbb333f5bf0f4440003ffecccfff03fc0000d5
  | 1, 10 => 0xfff0003ffff2abbb0000a0bffffff8021111d0002903320a4000
  | 1, 11 => 0xd540003fffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe64f757003440c20d30066c22afff2efff03f40c3cd3c011c119
  | 0, 1 => 0x3e72e7f003440e23f3306602201ff0efc87c83c0030023803c40
  | 0, 2 => 0xd103883cc01df0cfc690295198088077033301b00a0600200
  | 0, 3 => 0xc23d3200600203c3fd3f0834c0e20f300ffcbbfc20d303803c40
  | 0, 4 => 0xe00f100060020c3c02c300f44f3fc2ec0000000c18d183603640
  | 0, 5 => 0xe232233803c40e67f77c773773de0df0c66f66a3df2cffffffff
  | 0, 6 => 0xc3cd3c3883cc43c32c3ff03f45e23f3330f34f0fe3ff307fc3bf
  | 0, 7 => 0xfe0ff03ffffffe2322300fc0bffdbfda860c208e64f757ff3ff0
  | 0, 8 => 0x3ffcbbf19b08ab88fcccfffffff0f00b0c3cd3cf88fccc
  | 0, 9 => 0x19bd9a8000000e03f1238fc8bcc3cd3c388fcccf80f90066c22a
  | 0, 10 => 0x3dc2cdf993dd01dc0ccff03f40003003c66c22ae3ff3f077c33b
  | 0, 11 => 0x1c00c066c22afc0fd00ffcbbfffffffff00b0019f08ebff3ff7
  | 0, 12 => 0x1830828f7cb3fdbbdbabffcbbf3c32c3c77c33bffcffc00ff4ff
  | 0, 13 => 0xe23f3307737731dc0cc389fcdde23f33000344019b08ab003440
  | 0, 14 => 0x3f02ff88fccce03f12000c008e00f1037f37f3fe3ff3ff03f40
  | 0, 15 => 0xfd8fd807603223c32c3c900905c20d303f03f400000003003440
  | 1, 0 => 0x1c00c0f8ffcfce23f3300fc0bfc3cd3c366f66afbbfbb880c80c
  | 1, 1 => 0xfffffff6ff6fa1bf0afc06c02ae60f71388fccffc3fd2067c23b
  | 1, 2 => 0xe23f330f0cb0ffc0fd03ffcbbf1dc0ccc66c22affc2ec0770333
  | 1, 3 => 0xc3cd3c0003440fffffff063460000d10000000019b08bc0fc0ba
  | 1, 4 => 0xc3fd3fc0f00b003f02f066c22afe0ff03f03f40e3ff3f0110111
  | 1, 5 => 0xc03d12000c008c3cd3c3993dd5fffffff0e34e0e23f320660222
  | 1, 6 => 0xe3cf3c3f03f40fc02c030ff4f8e232233fffffffbffbfb003440
  | 1, 7 => 0xd103ffffff01c00cfe6fe6a03f02fff73f73dbf0aeb8ffcff
  | 1, 8 => 0xfdbfda87003003db2cbfffcbbffbb2abbfffffcfe3ff3060c20a
  | 1, 9 => 0xfffffebe8feccfbbfbbbf0ff4fe642657f8ffccfff2efc090095
  | 1, 10 => 0xfdb2cabfffffffbb2ab8f0ff4ffff2eff903d400230233080080
  | 1, 11 => 0xc000003ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 218 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 218 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 218 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 218 then wireAt i else 0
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
  | 4 => 6
  | 5 => 48
  | 6 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb01744bac717f4e74b8aff45d1545325a1c8b6e4099f59f
  | 5, 0 => 0xf17ac392db712380da130e1ed5db7fd0d4683e24cc33711ec00c174dbfebf3b5b4505e97b2213450a148ee09a11eebd49fe6882c9fbc9ef993b5cbb18a666695867ce0f0830b378e823f9d0e7a0e3c097283540e6d7b1e89638bcb0a5c77a6c15ba028a855ecd63d4ce84d9f4adb4df2499cf9b33b576e7937bfde2831b9e72c2f9f757d2856b883273aa8fd223dd03e1ee5d9171bf291b11b8af34b1936d61018d1728813cc57db12f3181e11bc8b8f06160c13058fe46504e776fa01caeab4
  | 6, 0 => 0xfcfb5a7dee03d179e990f4f1e975c7d9e412e5d9df321008df16e2f0db303c9fd7c2ee4fd0d157b6c70e3ce8b83c4765b6cca5e6b56b9880a58c2fe5a568b28b9fa9b1759774e46f7fa40e6c7c3a3973676f7004641f6b815929e4ca55d9e0474d81105f443e8d713d6e2c573afda5202f3d66202ac1145c26e19bf9233f255614f99a1c14de6d040d8a78630b40e5b703015179
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8410048100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x450
  | 5, 0 => 0xa9aaaaaa8aaaaaaa
  | 5, 1 => 0xaaaaaaaa
  | 6, 0 => 0xaaaaaaaaaaaaaaaa
  | 6, 1 => 0x2aa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 284 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 284 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 270 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 270 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (18, 22), (20, 22), (23, 22), (48, 32), (49, 33), (50, 34), (39, 35), (51, 35), (52, 36), (39, 37), (53, 37), (39, 38), (50, 54), (52, 54), (55, 54)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 6, 6, 18, 20, 23, 48, 49, 50, 39, 51, 52, 39, 53, 39, 50, 52, 55]
def r2sG : List Nat := [32, 33, 34, 35, 36, 37, 22, 38, 22, 22, 22, 32, 33, 34, 35, 35, 36, 37, 37, 38, 54, 54, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [60710287581216]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 51
  | 5 => 78
  | 6 => 23
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfea83db9f6bc1e67f1c4565eed5f4c46e0489b10d7d8b8bbcfa611c4ce96f127c66ddb25b67bae2bb5cd1c45ad1edc0aa466b15da001a7459bc4b34e9b09df3c98416f90862d6ae986292cc07e2e1c467ad5c050795f596074186e1b710b3af96fef3b5b6fb36403674a5c926390299562e5527a5a68a7d0550319764c5e833f39dab6ec342af870335c543932621ce02faecb1f2b82442b28b97ca122c591fc2219d14a217bedb51d99ce511a92254b1934c4390ccc5526068ca4ed03ef18e303d9532c0292bd4e01ecc068
  | 5, 0 => 0xad4e4a82a57c9232a52812d9a39b8c3d9d7c48f89bc4b34e93679564904b9e868f1cbef18f028b4c8c479de68c182d3489953895884c4fe3878f9fdd8767e8747e36a1b879d197a0759edc8c7168902f6fef3b5b6e9c74856d1db9bc6d038617688ac3ec6872583d68111a2b65b02edf6486db6d5f214d135db29b255b4308a2586a04e74b9d9e57474f2fa13a425c453a31fadc39ccfebc353a32d332d7b03e31d366d830d5659d30d528bb2faecb1f2dd509a12ce3c5992c3804e72b43d1ba27b801ee2352f7d62291965a1f14ab461d99ce511934c43918fdddf811927a610eb976a60e0d4c800c0af40509e3b79a082b934b0638ae10046f0bf603b87a4d
  | 5, 1 => 0xf9d3e5c6f61ddc86f2435318f0662f98ed38d7caea66ceade7324191e1f6ec58d8a4f237cedbbeccc7af0354b73d0fa7b4d37499b00fd0b7
  | 6, 0 => 0xfc6186b5f7570b67d1cd36f1bef1a836ba2e0454a5e2e6eb9bc4b34e963660d16fce627c67d0cec255bbd1f444608fe239ccfebc2932dee327b801ee2659db282352f7d61249c6e811927a610eb976a60893e0840322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff0000aa00aa00aa00aa3f003f003f003faa008800aa0088ff00ff00000000ff000000ff0000c000c000c000c0af00af00af00af
  | 0, 1 => 0xffff00c000ff000000000000ff00ffff00c000ff00c00000ff000000ffaa00aa00a000a0bf00bf00bf00bfff000000ff00ff
  | 0, 2 => 0xaa00aa00aa000088008800880088c0000000c0000080008000800080ff000000c00000c0008000c00080ff00ff00f00000ff000000f00000
  | 0, 3 => 0x44004400440044aa00aa00800080aa008000aa008055005500550055c000c000c00000a000a000a000a00000ff00000000ff000000000000
  | 0, 4 => 0xcc000000cc0000f000f000f000f0cc00cc00cc00cc40004000400040a800a800a800a8ff00ff00c000c0c000c000000000ff00ff00c00000
  | 0, 5 => 0xea00ea00ea00eaff00ff00cc00cccc00cc00000000f000f000f00000f000c000f000c0f300f300f300f333003300330033ff00cc00ff00cc
  | 0, 6 => 0xff00f000ff00f00c000c000c000ce000e000e000e0fa00fa00fa00faf000f000c000c0cc008800cc00880f000f000f000fcc00cc00cc0000
  | 0, 7 => 0xf0000000f00000ff00ff00f000f0ff00aa00ff00aaff00ff00aa00aafc00fc00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc204941c204640c2486444204640d0046408118f40ce046408118d41cc04640c118b40c204a40c2245420204641c218540c204440c20404
  | 4, 0, 1 => 0xc205f40c205e41c205a408170d40c205d40c218540c170b408168d41c26c640c168b408119941d804640c205740c258540c255440d30464
  | 4, 0, 2 => 0xc614b41c205740462d940c26c640c206340c270541c2054488284641c118b408150d40c150b40c204640462cd40cc54641c205c48020464
  | 4, 0, 3 => 0xc206440c2505408614d4
  | 5, 0, 0 => 0xa694635439a518b500308151030811a9500204635000c118b40c2a86a5430a61a950c298119480a694650c29a501430a505c50c20462d620c204650e89a719470a69565
  | 5, 0, 1 => 0xc2981694308118d51c294119430ad04650c294151470a694650a504635510a69465b829ad19470ac94650e50462d401c204640c2055194342694650a69463d430ab9465
  | 5, 0, 2 => 0xa695c35439a570b50cc08119429a568d500308615030a6c8650c295ac5439a568b50c29b019430af04650c299ca5400c205640a6946654762694651c308119430a66a95
  | 5, 0, 3 => 0xc2aa519470a61a959a518b35430a69d650c2946d9400c204640a61a935470a695c50c21a9c543986a4b50c2d6519430b404650c2940c5430a695f50c294615430b39465
  | 5, 0, 4 => 0xc20611943e82046500308171030811855e4308119470a695750c29c119669462d950c2981596e0c204650c2e0119479a518b50f708119430980465
  | 6, 0, 0 => 0xc2d2694660030a695651c30a694660c29a518d60c29a5b4660070a694650c29a51a960029a518d50c29a504660039a518b50c29a518b60030a61a950030a604650c29bc9466ec30a694660fa0a69466
  | 6, 0, 1 => 0x30a695c5e430a694660c2e2694660f70a694660c262694660030a694650000c20464
  | 7, 0, 0 => 0x30a69465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe013b50a9add9fced408fff001d6fc02522605efd2f
  | 0, 1 => 0x1fffffc00003ffffffc01481ff3b5083fff9ff5bfff
  | 0, 2 => 0x9da8012b1022002004a4400eb7801291003fff0075be00
  | 0, 3 => 0x2043893b500276a00312bd59488013910805200075b800
  | 0, 4 => 0xa14a01bd1bc2d72e60000c09d8851fff302520007ffc00
  | 0, 5 => 0x9da9d5fff732d70006f4600de8d81bd7bcd28d19ffffcc
  | 0, 6 => 0xffffe0428432722706fd6fade89816b942085c87dae500
  | 0, 7 => 0x650600fffde1fffcabffe157fe7fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffe1b40a83fc1f80c008fff17fc01d03c03e006f82f
  | 0, 1 => 0x1e01f00003a07807c01ff17e1b40a83fc1ff00740
  | 0, 2 => 0xda054030023803a0000000e00e81c01d03ffffff00740
  | 0, 3 => 0xf04f881b40a800000792fd5f00f801800807fc5ff00000
  | 0, 4 => 0xe00e81fc1fc3c73e67807c00d8051ffffffc00407fffff
  | 0, 5 => 0xfdafd5ffffffc70467f07f0f00f81fc7fcc38c19f8e7cc
  | 0, 6 => 0xfe0fe0038033f03f07fd7fafe0fe1c31d2007c07f8e7cc
  | 0, 7 => 0x700740ffffffdb5dabffc5fffe7fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 4 => 11
  | 5 => 17
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf2435318f163077ae589c31d7a18842a71c5edff6ec8470c65b02edf59d428703e92b4f52291965a0d7eec1e
  | 5, 0 => 0xfc6186b5f0967311d8b524c4a5e2e6eb8436b7c77be4219c6fce627c64034ed863f25c0d567cb6dc56438df534b6f3f32cafc9f720e4b6530cb0f0eb04b6b3d2005678fc
  | 6, 0 => 0xfab4a6ae6e2182753ed527900ed4e76f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x208040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4010
  | 5, 0 => 0x22aa2a222
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 36), (6, 14), (6, 22), (6, 38), (8, 40), (10, 14), (10, 26), (10, 42), (12, 14), (18, 22), (18, 26), (20, 22), (24, 26), (28, 30), (48, 32), (50, 34), (44, 36), (52, 36), (44, 40), (56, 40), (44, 46), (50, 54), (50, 58), (52, 54), (56, 58), (60, 62)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 6, 8, 10, 10, 10, 12, 18, 18, 20, 24, 28, 48, 50, 44, 52, 44, 56, 44, 50, 50, 52, 56, 60]
def r2sG : List Nat := [32, 34, 36, 14, 22, 38, 40, 14, 26, 42, 14, 22, 26, 22, 26, 30, 32, 34, 36, 36, 40, 40, 46, 54, 58, 54, 58, 62]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [66229404442656]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 13
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb6cffbaba0d445b49e7b792b98532ea05520dbb94a70dfc03b0dd74531c95a622d5e13cc22ae17d3226651e717b655ee087e73df
  | 6, 0 => 0xb88e7d9f9e7b792b9c08994090cbb5b285d3f3cd7d2307bf5f32b75e4a8681083ee011901a3d9d911a38d8140c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000044444444444444440002aaa80002aaad555000055550000aa00aa00aa00aa0141414141414141422222222222222220000000000005555
  | 0, 1 => 0xaaaaaaaaa0a0a0a1555555551111111002a802a802a802ac44444004444440088808880888088800000000155555556aaaaaaaaaaa80000505050505050505
  | 0, 2 => 0xaaaa8888aaaa88895541554155415542a2a2a2a2a2a2a2a5555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x72050d539062629c831194e41896a41850a520c46529c833214620954a920c28549062329c614154e3118aa4188205
  | 6, 0, 0 => 0x10620a940720c4653cc8310580920c41501c6209552720c416392431058e4188266390711058072082d53c08310580720c41579c831059c720c416
  | 7, 0, 0 => 0x720c415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000e7de44505407fffabf800c74c7c0a5ca43c1821bba00007ff
  | 0, 1 => 0xfffa43cfff1bba38b383f1821b8000003b8000ffffffff8005a35bc3
  | 0, 2 => 0xfabfbbae7ce7fcbdebfbeffffc3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff026703d004507f06eff80f910d70d7c8accacbcfc2ffba0000488
  | 0, 1 => 0xfffaefffffffff28f2837fc0ff98fc0ffb8000fd98ffffb775335343
  | 0, 2 => 0xfc2ffbaffcfffcfceffbefccfdbc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 19
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x466f8975
  | 5, 0 => 0xf4d1c4a8ca011d10c492eaf1b916002eb88e7d9fb26930b2a540dc199ec97306915cd87790cbb5b285d3f3cd80f700db6735fba74c93db9b1a3d9d910d4f12330c99170a0a06927500ec874e
  | 6, 0 => 0xfd6d7d12ef945754a4e5cfaca21300478159b529616ad6cd4a759e842957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000600004000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x8a7122d2863251
  | 6, 0 => 0x1489b459
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (3, 35), (4, 36), (5, 37), (6, 14), (6, 22), (6, 38), (8, 40), (9, 41), (10, 14), (10, 26), (10, 42), (12, 14), (15, 14), (18, 22), (18, 26), (20, 22), (23, 22), (24, 26), (27, 26), (28, 30), (31, 30), (48, 32), (49, 33), (50, 34), (39, 35), (43, 35), (51, 35), (44, 36), (52, 36), (39, 37), (45, 37), (53, 37), (39, 38), (44, 40), (56, 40), (43, 41), (45, 41), (57, 41), (43, 42), (44, 46), (47, 46), (50, 54), (50, 58), (52, 54), (55, 54), (56, 58), (59, 58), (60, 62), (63, 62)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 6, 6, 6, 8, 9, 10, 10, 10, 12, 15, 18, 18, 20, 23, 24, 27, 28, 31, 48, 49, 50, 39, 43, 51, 44, 52, 39, 45, 53, 39, 44, 56, 43, 45, 57, 43, 44, 47, 50, 50, 52, 55, 56, 59, 60, 63]
def r2sG : List Nat := [32, 33, 34, 35, 36, 37, 14, 22, 38, 40, 41, 14, 26, 42, 14, 14, 22, 26, 22, 22, 26, 26, 30, 30, 32, 33, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 40, 40, 41, 41, 41, 42, 46, 46, 54, 58, 54, 54, 58, 58, 62, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [69540874559520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 11
  | 6 => 292
  | 7 => 534
  | 8 => 160
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe211071fb6eed59cb171b9109960d58d80acd3837d6e225b4cd75e002baf86b425dda37c214f83c51d3e1ee1
  | 6, 0 => 0x25f5b6ce235a85ce22fe4cef227f24ac20764c8c1f5aed031f1bb63a1e50bf561dbce7291d093c711c9737191c22b9e11bea85751bb968751b9d496a1b9a70681b2109c51b1ee1621a29af2119068c9d18f0cf6817eb03f116a59d5514f9ed6514c3af7b140a689f1396ebd41314630812e55c101263f20b1105b1e810f67c011060ff8e0ffb10dc0ff0ac860fa8b30d0f694bb10f4b7f560f4aea010f03be700e79a70c0de1bbc50cc02ae70bb2b8d70b10de740aed696c085d7afa0838a80b080a3e6d0802035c07f9f716078579de077a496705c3c289047ba51d03b34bc002856c0802085d5201c3bc7d00cc359400cbea9000710e4100517073001b1c23
  | 6, 1 => 0x52de306d526c17e9515f18c3504355824e8570d14dcc17ce4d77ab074d461be34c83fa624ab4655c4a993d914a7d1e864a5305234a4246a048abebed475a25234744eb64469717b5468652ba465d31f0464824b3464112e54542974f4396c3e0433f33df42792c7f4274edd640b46f823fea2dc83e12c7723dc217533b0eb3d93814eae7379525d737178ada3592f8be338e7bf1335ad98e32fc7e7c32c6bc9332a7ab6131c3429f31b46110319bf51e3120d3d73005149d2f1e7d5a2ecc4cda2eb322642ddbec7c2d1c918b2c335cad2b533c942a9652ee2a39884f29b0dc7c2979221b2930661b2923be04287b697b2801900927f1c1e226974f9b2611ef1a
  | 6, 2 => 0x865858bb854eac1883db0476833bb76a832bee288178cfdc81252cfa807d50ad7d8764d97d5bca797c72959b7b8a00b17b3832d67a56c64c7a383b447a08242279bf63cc7962f6f278e6aef276dd4445748b079674709df073e5da6673cb755b72ae08b5729b66a772887291727ec2cc6e7d846d6e6165626de07b1d6d90d0f06be933226a465eb669fc22d76995a67d67ae2a06679556a4664a7a6265953d1d63d624c2637be9d162adf7586144ead661213a65602fe5745e5908365d6f028e5d58ca0e5bf6d3915bd4f6e35b49d8815ab2c8e85a47871e5a24d2075960d6af57048dac562dc4e05602fb7755e7488a55cf9c625519af9953b9ba09539d9afe
  | 6, 3 => 0xc999470dc80301e4c6a03533c63e45b8c52bd5cfc42c3441c4175bbdc2a2629fc2953df6bf34b63cbf06a4a6ba04a7adb74640f0b4f821d3b3aa45b5b312af53b297ea32b2045cf9b17d9391b0cb11c9b088540fae5de8edae0f20a9ac3b18ecaa94659eaa7810b9a9d8fc9da89a1b07a87dfbfca7cf13d7a7b0e629a794c71ea65a6459a6113df7a5b2a0a9a52e65f8a52a55a5a4a14780a4852875a4751f1ca38ba23fa173404aa05e96c0a03bdef99ff40f549f189f049d3c1a93976a375b94c028798f1475508ef856458ecab2c08da3b4098d8bf1178d3ea8b88c833b648c671c598b2733418ac8737d8ab797c6878e82d687846d87875d8dfa868e67f0
  | 6, 4 => 0xfce7d325fb97bc66fb842381fa17753af5e027dff314027af25acdc1f07b17e7ee23a80ae7b0eb27e61ea7a8e526d930e4471a2ee22d262ae204c387e112c699dcda5cb3db76dfdad9afbb96d8e977e2d8a4cfcbd881f9bed5cd44c6d59e56b2d57cdbabd1c5a1a2d1948ab7d184007fd061f1fecf994254cf4fb630cdfd02b4cc488516cb3e53c3cadfa874ca1c25c8
  | 7, 0 => 0x14d1b9a31423330214190fa913602ce5135a76ff12e4a74a12d6319e1227f09d11cd590511514c7710deced510d0ce6c108dfb00104dd56b0fcf05c80fb57c4d0f856abc0f4d50c40f4801f60e82fdc10de050250d8893c70d8247cf0d52fdb80d4b6ee40d3c03aa0d2f75e70d15891c0c1f09b30c1b94cd0b6fa0600b236e970ad0b8df0a3643350a0eeb5709646595094a91aa0931d26309213d8508b794fb086df8bb084975360816162107cb813407957a08076287e406a471e505deb16905dba0bf0532d23704e90f2c04da22f2047d93b6046a52d9044d2a6103fa65070229321f01a4b024018e690b0129179e009978f5002f48270013291c0012918d
  | 7, 1 => 0x2d0b08af2cbfb75d2ca016f22c002f4b2afbe5a92ad101ba2a20277c29f4eb2e298caa252984acd3290c466228d4d794287632fc286f8452270591c126f8f64c2634faf42611ef1a255cb14a24fc8f4624bc32c9246a0b8a2399309c22714da721d7edd5218a64562125b1672118d8ca20e11eae20a7df211f2a40481f020d2d1e99e7201e9561b91df5c4f81dc0ed751d7f6e6c1d1ff9bc1cbc7c481cb356241c6686f61bb968751b13bb7c1b01564c1ad0889919dc4f5a19d6e25419bfab7f194d1ac7194a9f681929eff618b26e2218917f94182bf8cf17e17fa417cd36ca17be0f8e17919cb6175cc03e17155ba21702826616c4ecbb161b607615653d68
  | 7, 2 => 0x472aea914710646846bf1511465d31f04566e4914516d089446cd0eb441ced8e43f8662a43c2fb03432c864e42e485104173da3e407276513fea2dc83faa646c3e45de773e1439d73e12c7723e098a5f3d71fd593d051bed3c8ba8af3bfbc27a3bb02c833b7006ee3a987e5d39027ef6386ff292386da0673851a76a380acf4537e2065137c82cde374701c636f8386a36dc39d836d0471c36c90eb03645a01a35dc57f13582312934ea9d8534824e4b339c7f503376f899337026a6336ba6b932e3387432c3ca6c328aacd032681bf432447a0d31ed32dd306caa7b2ffc54752f3d7c162f1c546a2edd7aa82ed106232e5969022df55eaa2d7eac952d4ca52a
  | 7, 3 => 0x5e0044cb5d58ca0e5affc35a5af33ad65aeb2e685a107d7559f337a659d8d2e559d88ff45954abc0594545ac58cb110658a0de18589b9a1a58039e4a57d412c6570229de56711b3c561e172c55440dc2554258ff54d197f45498b4a95467015e5431b23f53f8e5f453b9ba09539837aa5387857053525342522f6d7b5206b0a251d54e5151bb2a8051750ba6505da39b5051ca7b4f968dac4f87c10a4f6848214ee29ddf4e5a8cf94d8bf2394d20604a4d19e5974c2e2dab4b59e9114b2460544ad4adef4acc8af24a993d914a5305234a4cd7ba4a07ce4749da573b49bc18a34910e1cf48f220d548bfb0db47a7bf18478f50af47610a6f475a2523473a6d92
  | 7, 4 => 0x7d4a419d7cbd2ffa7c8a058f7b81fc207b477b657af3b7bb79ff987879f15f8f78fb8769782718a1774c34fe7588598473cb755b73b7125c72ab5f4f71d566ee717b509b715db15b7155f4057152b6dd710fb16270065eca6f987e2f6f43ea976f29ed786f1a97ad6eacfb596e7d846d6e0026636cc833996ca5bfe46c9372ab6c873f416c6b07056c66891b6b5844706ad97ffd6ad8fe906a161b4269cae70769548d2468badc8d68832f49684bfce067d1992867bd3c876772bf216722c013670425a966759eef664606fd65df9c0164ef0a7e6363145662a28417629c6e7c629b960b62415fa361eeb4f561d9161e60a462ac5fc4a3aa5f71edf25ef7581a
  | 7, 5 => 0x99b7a33f992257e6991ca95b9903f63698b7a53898b0bfec98a20661981278089811ba8397c7f1679791bdef97680ef196f04a0d96d0bba0966058719603bfef95384cc5951eb3b89476bea79226572c91b41eab90113c018f1475508e3ad9088e29d7d78da3b4098d7bbbdb8c839dfd8c833b648c3afb688ae6d52d8ac8737d8a452ef08a224c2889f3be178945ac3a88c3bb4f883db46387846d878766ecea8737715887276c6e86bddedc868e67f086489b9786453eb9864345b385079a6384fb284784b1beab843f1833841cbaf9841b456683db0476834bdbd48285a5d8816d22cc81414c05810bc5d87f9934147f7cb5047edf668a7ea436517e7424c0
  | 7, 6 => 0xb9cd3fe6b75d2cebb6d59dc0b6c7113fb6b0cc98b6622457b657f013b645a547b52c4562b4826f84b4800872b312af53b292ea5eb28a2fa9b275c1e6b259a2dbb177d426b167703cb0e446edb0c888bbb06180fcafbbda67af7e5c2daed8e7ccae7a07f8ae43e66cac64da7babea86aeabbb8f22aabb0592aa9ee687a9744f92a8d0e661a89a1b07a86c7320a862bd1da826a19ea7c8dcf2a7b0e629a6ff0d79a683dfdba6768364a6365dcfa5d62380a52e65f8a4a14780a3f3bc78a37f1985a333f748a317fe4ba214873fa10922f3a0a58af59e99c5e79e68ddc59d3e8f329d26726b9cdc8e519c6d66999c14133a9b9703f59ad9e68b9abebe1d9a470735
  | 7, 7 => 0xe2b96760e1d5d790e167d6cae112c699e0e4ad7bdffb111edfce5343df99d6a4de91cd35de165839dccf3521dc56894adbcb2692dbba46a7daa08db0d9c9b650d95b6233d8df48fdd809fbf4d7ad4458d7870bfed520732bd4f0f799d4eb7512d45e380ed41e742ed36c2b26d10ff778d0973915cd36b8c2ccf29522cc4f8ac5cc06253ecb71db68cb349801c9fb379ac9d81675c9bbf76ac9a339fdc90b667ac861da35c78f981cc748c8efc7183362c6d9a3e1c6769c01c6478a4cc56938b8c35cbd48c3583e79c2542d04c245b8f5c0e46e0dbf06a4a6bd575833bcf03cf9bcd904bbbbecc5edbba81f8dbba3605bbb67b744bae435a9b9f8d31ab9f6f76e
  | 7, 8 => 0xffc5cc4bfd03f230fc926e0dfc3228fbfba0428cf9552142f642186cf4b893baf2b8f010f1bbfcddf0e4d49bf0759b76f07522b8ef4e4952ee7eeecbe7e58adae70ef770e66a462de542f83be50cd6afe419deb2e30df211
  | 8, 0 => 0x4c8d80f449d837ae4716cec646bd3866463a0f17449d41de4488eff643cb072843a4cbbe3ff1a89f3eca17bc3da141243bcc4b8e3b8c25f93b6b92a33a842e223889bf72386dc675376a4f693661bf2534bca48e31dfadd331c32ec33069bd2d30452eee301873802f1583e82ea7d59d2d2b64b72c8995d12c46123729ac83962900b4f72781934224f1d90e249d63ef22b3913a2205790021f40ce01eb180c41d3ebfa81d291e511c1160c61b9b06e3196939d218ed5c0818bc18ae16ed244d14352eb4141f8fdd140ddc3211b6e00f10af57190d31a8270c56f7340b8bbf6b0a4a180909213d850801277904be9b5d0499b2c101dd076b01c0cf2f002f4827
  | 8, 1 => 0xb6b375dab4800872b3eb29e3b35ff266b275c1e6b1838f47b141b29aaff87daeaf1d0a4eadb8d1c0ad1f9a1cab8e1314aaea7c7eaabb0592a8fc3611a888922ba77db8c7a7787976a3bd12ada38fee89a0c5688aa039bc4599f9d8c3993e76f197e410729790a9e0967edfc895546bd09492ddb292427637902d5b0c8f9730f68c0b847c8b02f438895dd9a188c8f8608899f1fd86ac8c4883490ab080067e947a51c3047a076bf277afb27775a3370772f58c2c70e422b06f36b6b86b3d020a6952e2d9684ad96a64d6e24c628c80ec60c081b7608a602b5ce560465b1760205a0f56b158bcfd23563a36375619d07f555e780a5514da2a53fb90b34f230810
  | 8, 2 => 0xfe96364ffd1304b1fc4e4806f8350b36f198da04ee9b0dd6edf6a642ea982129e72b167be4386609e3cc9162e183f5d5de2570bcdabcacbbd7a32b09d41e6794cd52d7cdc9d81675c88323f1c7fd48dcc7abb727c58557c3c2d474bfbfd6d0e9bf75efa6bd4946fdbb67b744ba11faf3b806c79fb7794bf6b72db5ffb6c414e4
  | 9, 0 => 0xee12c54deab44034d43a869fba47a138b749d50ab40748eea0e1879577cbd18269742fbe62a89ff75d017f5146d957713e51fe3b3ba45360358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff33ff33cccccccc00000000aaaaaaaabbbbbbbbffff0000ffff3333ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccc33333333aaaaaaaaaaaaaaaa
  | 0, 1 => 0x88888888888888885555555555555555aaaaaaaa88888888ff00ff00cc00cc00cccccccccccc000088888888bbbbbbbb0f0f0f0f0f0f0f0fffff0000ffff0000
  | 0, 2 => 0xcccfcccfcccfcccfaaa0aaa0aaa0aaa0bbbbbbbbbbbbbbbb333333333333333300ff00ff00ff00ffffffffff00000000cccccccccccccccc0f0e0f0e0f0e0f0e
  | 0, 3 => 0xfc00fc00fc00fc004444444444444444f0f0f0f0e0e0e0e0ccc0ccc0ccc0ccc05550555055505550f0f0f0f0c0c0c0c0aaaaaaaaaaa0aaa0f0c0f0c0f0c0f0c0
  | 0, 4 => 0x3333333333303330f0f0f0f0f3f3f3f35555555544444444ababababababababffffffffcccccccc00ff00ff00cc00ccffff0000ffff030300000000ffffffff
  | 0, 5 => 0x5555555555505550ff00ff00fc00fc00f0f3f0f3f0f3f0f3aa88aa88aa88aa88aaafaaafaaafaaaf000000003333333354545454545454543332333233323332
  | 0, 6 => 0xff00ff00fc00fcffffffff444444444444444400000000bbbbbbbbaaaaaaaa0f0f0f0f0c0c0c0cbbb3bbb3bbb3bbb3ccccccccccc8ccc8333f333f333f333f
  | 0, 7 => 0x8888888888808880fcfcfcfcf0f0f0f0888a888a888a888aff03ff03ff03ff03bbbabbbabbbabbbaa8a8a8a8a8a8a8a83330333033303330ccccccccc0c0c0c0
  | 0, 8 => 0xf0f1f0f1f0f1f0f1ff00ff00ff03ff0300ff00ff00ee00eeff00ff00ee00ee00bbb0bbb0bbb0bbb000fc00fc00fc00fcaaa8aaa8aaa8aaa8ccccccccccc0ccc0
  | 0, 9 => 0xbbbbbbbb000000005544554455445544aaabaaabaaabaaabff33ff33ff33ff33f0f0f0f0f0c0f0c0cccccccccc00cc00aaaaaaaaaa88aa880f0c0f0c0f0c0f0c
  | 0, 10 => 0xff00ff00440044008880888088808880ffffccc0ffff0000ffffffffbbbbbbbb888f888f888f888fffffffff333333333333333300000000ffffffffaaaaaaaa
  | 0, 11 => 0xffffffffccc0ccc0ccc0ccc000000000cccdcccdcccdcccd3333333333003300ffff0000ffff111133333333333f333faaaaaaaaababababb8b8b8b8b8b8b8b8
  | 0, 12 => 0x5554555455545554323232323232323255555555545454548b8b8b8b8b8b8b8baaaaaaaaaaafaaafaaa2aaa2aaa2aaa2fe00fe00fe00fe00bbbbbbbbbabababa
  | 0, 13 => 0x888c888c888c888caaaaaaaa88808880ccc8ccc8ccc8ccc84444444455555555cccccccccccfcccfaaaeaaaeaaaeaaaef3f3f3f3f3f3f3f3cccccccc88888888
  | 0, 14 => 0xbbbbbbbb88888888ff00ff00ff11ff11444044404440444033373337333733373333333322222222ffffffffffff3333c8c8c8c8c8c8c8c8aabbaabbaabbaabb
  | 0, 15 => 0xccccccccccffccfffffffffffcfcfcfcffccffccffccffccffffffffff00ff00fffffffff3f3f3f30101010101010101ffff0000ffff000fbbbfbbbfbbbfbbbf
  | 1, 0 => 0x55005500550055fcfcfcfcfcfcfcfc0303030303030303fbfbfbfbfbfbfbfbfcfcfcfcfc00fc00000000000c0c0c0cfffffffff0f0f0f0ffbbffbbffbbffbb
  | 1, 1 => 0xfff0fff000000000fff0fff0fff0fff00033003300330033ffaaffaaffaaffaaffffffffeeeeeeeeeeeeeeee00000000aaaaaaaaa8a8a8a8eeeeeeeeeeeeeeee
  | 1, 2 => 0xfffffffffff0fff00000000000ff00ffffffffffffaaffaaffffffffffccffccffffffffffeeffeeffccffcc00000000000f000f000f000f1111111111111111
  | 1, 3 => 0xfffcfffcfffcfffc00000000ccccccccff33ff3300000000fff3fff3fff3fff3f0e0f0e0f0e0f0e0ffccffccff00ff00fffffffffffcfffcfffafffafffafffa
  | 1, 4 => 0xfff0fff0ccc0ccc0ff11ff11ff11ff110000000005050505ffeeffeeffeeffeefafafafa00000000fafafafafafafafafcfcfcfcf8f8f8f8000000000f0f0f0f
  | 1, 5 => 0x555555550000000000330033ffffffffff33ff33004400440044004400000000000f000f0003000300030003eeeeeeeeee00ee00fffffffffffafffa
  | 1, 6 => 0xccccccccc8c8c8c8eeeeeeeeeeaaeeaaf3f3f3f3f0f0f0f0fffffffffafafafa00000000eeeeeeee00000000fff0fff0fcfcfcfcfcf0fcf0f0f0f0f0fcfcfcfc
  | 1, 7 => 0xffffffff11111111fefefefefafafafa00000000ffccffcc000000001111111100000000fcfcfcfcaaaaaaaaeeeeeeeefefefefefefefefefcfcfcfc00000000
  | 1, 8 => 0xffffffffcc88cc88eeeeeeeeaaaaaaaaff00ff00ff0fff0ffffcfffcfff0fff000000000444444443333333333ff33ffcc88cc88cc88cc88aaaaaaaaaaffaaff
  | 1, 9 => 0xc000c000c000cff44ff44ff44ff44fffefffefffefffeffc8ffc8ffc8ffc8ffffffff03030303eee0eee0eee0eee00033003300ff00ffeeeaeeeaeeeaeeea
  | 1, 10 => 0x5050505050505050005000500050005ffffffff000f000f00000000ffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80302010f5080302010e5080302010d5080c02010050403020b005080302060a50803010009508030201055080702010050403020605504030201005
  | 6, 0, 0 => 0x12081f0211246230802060022612081a110f13612080c1a110e61221030211006081f02001420612081f02111e612081d1100136120803021c1b612080c1a110d6120803021914612080302051461208031811156120803021716612081514091361208031100106
  | 6, 0, 1 => 0x120802112513623082e0206006080c1100092061208032d112c60803021c0f2061204031100096080302112b20608031a06002a6120803022914612080302002860803021e1420612080302002760803020d1420612080c26110060803021125206080318110e206
  | 6, 0, 2 => 0x1208031a1514612080302170e6080215141320612080c02380061208021100376120807110009623080c02060d636080302113561208021e14136120802341413608031100332061208020d1413612080302321461208030231006080302003020612080302112f6
  | 6, 0, 3 => 0x80326001420612080302403f612080326110d61208033e1c00612080302173d612083c02110e612083c0211246120803182c1461208031105096120803023b146230802060f13623080c02060e60802113a132061208030200396120803020f3961208110033136
  | 6, 0, 4 => 0x23081a06001361208441a11006080302400020608031100482061208034711006120846021100612080211004560803111e092061208441d110061208030243146040302110020612080326110e60803110d092061208020014426120803021c4161208031115096
  | 6, 0, 5 => 0x4030206002a6080302110520612082e020014612084c18001461208034b4a006080318110f206080014091320612080302381e612080c1a110f608070211002061208111e091361208030249146120803061e0961208110d091361208020014226120803021b146
  | 6, 0, 6 => 0x23080c02060f6120803021630608030206052a6120803021700612080c110033612080302170f608030211292061208032c1409612080c020e146230844020600608030201002a608070206002a60803021115206120803021124612080c020d14612080c0211256
  | 6, 0, 7 => 0x1208030241146125503021c00654080302114f61208030211536120803181514608031a0014206520803021551612080211291361208031a111e6500803024f14612083c021100612083c02110f612080302114e612080302110a612080302114d61208030206156
  | 6, 0, 8 => 0x1208030215516120803021c1e612040c0211006120803021159612080c110d096120803021c0d623081f020600623080c1a06006120803025814612085702111e612081f020e146120803025630612081a0014136080318112c206120803261100612080326110f6
  | 6, 0, 9 => 0x125b03021100612080c021105636080302061e6120844020014608030600092a612080302172b65208030051096080302111b206120803110e33612080302005a61208030240166120803020e30623080302061e612080c110e096120803110d3360803022c14206
  | 6, 0, 10 => 0x120861020014612040302110e612080302116060403020014206080c02110d2065f0803025e00612040302110d61208031514096120803025d00612080c021115608032d110020612080302155c612080c020014612080c020f146082e0211002061208030215396
  | 6, 0, 11 => 0x12080302116460803020514206120803021125612080e14091360403021106006120803023b39612081f020f14612080c1a00146120803021163612080302400e6120803110e486120802113a42608030e140920623080326060061208030262146080c02110e206
  | 6, 0, 12 => 0x52040302110061208031100336120803110f33612040326110060803021514206080302110100612080302116761208030200306120803020f306120803021566612080302112b612081f0211296120803021165612080302341462308060009136120803020d146
  | 6, 0, 13 => 0x8030f140920612080302116a612081f6911006120803111e096080c02110f206120403021100612040302110f6120803113409612080302681561208032600146084402110020608030200392065f08030206006540803024f14612080326110561208072611006
  | 6, 0, 14 => 0x1208111509136120803061509612080302116f6120803021c6e6086102110020612080f14091360803026d00206120803021c2b608031115092062308030206256120803026c146120803024000612080302400f6120803026b0061208031100486120803110f486
  | 6, 0, 15 => 0x803021c16206120803155109612080302601461208030211756120803021132612080302007461208030215736720403021100608030211242061208030271156080302111e20608110e0913206080c1a1100206120803117009612080302381561208030211056
  | 6, 1, 0 => 0x1208030211786120803022b14612080302163962308030201006120803021c196080302060e2a612080302251461208030277146520803020e516230803060e09612080302113b61208760211006080302060d2a623040302060060803021700206230803060d096
  | 6, 1, 1 => 0x80302161420612080302401961204030200146120803020e3961204030211056120803021c756127903021100608110f09132060803021c0e2060008030201005230803020615612080302111b6120803021c156120803021143623080302060560803021c56206
  | 6, 1, 2 => 0x80302060f2a61208030278306520803020f516120803021c786
  | 7, 0, 0 => 0x12083c0302110077e12080302001471204030211002a712087d0318110e7120803020f1451712080302154f14752120803021115712080302113a14712080211060e1377c120803020f1477b12080302110071208031115000971208030211007a752120803020014752120803020f1470008031a1100206
  | 7, 0, 1 => 0x2308030211060d708860211001320712080369110085712080384020014712080383021100712080302110082700120803021514612080302111551781120803020e1470012081f02110e60012081a11001365008030200142078112080302112c7120880030215147120803027f110077c1208030211157
  | 7, 0, 2 => 0x803021c0020623120844021100712088e033e1100712080302112c8d7088c030200142071208070211002a71208038402111578b0803028a110077c080302110e20712080386021189712087d03020e1471208030211380f712080302881115712080302001487712080311060f09712080302111c0e7
  | 7, 0, 3 => 0x1208030200143971208030211169172312080c02110f712088e0302114171208030211052a712080302114a0e78b120844021100712080311009009712088f03021c00723087d0302060071208861f020014712081f021100207000803020e142062308030211060e750120802001413700080302112c206
  | 7, 0, 4 => 0x12080302110f9671208036902110e7120803021124007951208031100097001208020e1413694120803181100793120803021100712080302111e2078b12080c02110071208030200142a712088e03021514723120803021116712089203110009708036902001420712084c030014097231208030014097
  | 7, 0, 5 => 0x12089a0302110e77c120803110f097991208030211007088e03021c0020712080302111e35752120803110009712080302111614700230802060013608030211008520700120803020039612089803026d0070803021115002071208038602112c712080c0211001479708030211002071208030200145c7
  | 7, 0, 6 => 0x2312080c1a110070012080311150967c810803020014781120803024000750080311000920712080211008513712087d4c0211007120803020615007001208030f1409612080311005109712089c03020014712080200141320712088c039b110070012080c02110f612080311151409708038602113a207
  | 7, 0, 7 => 0x89f0302110020750120811000913712081f02110014708030211009020712080302110e9e7088c0311000920712087d03110e09712088e03020039700120803026d00654120803021514712080311000987712087d0311004870803020014209e712089d03020014712088602113a1372312081f0211007
  | 7, 0, 8 => 0x1208030211341470012080c1a110069508030211002071208030200146671208031811008d712080302110d14781120803021119712087d0318110f7230803020014207120803a20215147120803a1021100712080302110e9177c12080302114972312080302111e7000803110e09206120802110013a07
  | 7, 0, 9 => 0x12080302110030712088e03026d0077e12082e02110075208030211002071208030217009173612080302111e7120803021100a5712080302111c0f71208a4039b11007001208110e09136120803a302001471208031100092a712080302111e1470008031811002061208030206009070012081f02110f6
  | 7, 0, 10 => 0x231208031a110d712088f03020014700120803021124612081100091320794120803110009781080302110096712087d0302111577e0803021100207000803020f142062308030211060f71208a70302110070803021115142071208030215005177c080302110f20712087d03020f1471208a6030211007
  | 7, 0, 11 => 0x23120803261100712088e0302110d712080ca202110070012080302170060803110009209e700120803021c1661208036902110f712089f030211417087d0302110e207231208031a110e7501208031d1100708030211008720712080302a911007120803020615147000803021115206a81208030211007
  | 7, 0, 12 => 0x1208031a110d61208030268001470012083c02110060012080302114e6120803021100ac7088e0302001420712089f0302113a712089a0302110f7120803021100ab7120803021100aa712088e0302111e708861f021100207501208031a110070023080c020600600120803020615681120802110e137
  | 7, 0, 13 => 0x8031100140920712087d0318112c70803b0021100207120803860211297001208031a110e6120803020014af7120803a2026d0079712080302111671208031500140970803021100202a72308031a1106007235208030211007941208030211497230803110009207120803021100ae7ad1208030200147
  | 7, 0, 14 => 0x50120803021c00712080302151451712080302110f9e723120803023800712087d03110f0977c1208034b1100712088e03021700700120803021c5662312081100091371208030211400070012080326110067c1208030215147120803021100b2712088e03021c167120803b10211007521208030215147
  | 7, 0, 15 => 0x1208030211b700700120803021551612080302b611007120803b5020014712080302380014712087d03022c14712080302110f917120811001409137120803028815147120803021c003071208030600140977e12080302113a7000803110f0920600120803023a146b41208030200147120803021100b37
  | 7, 1, 0 => 0x12080369020e147120803027100147080302110020bb712080302112b0070023080302060e61208030211ba00712088e03021c56712089f03021116712080302340014723088c0302060072312080c0200147120803b90200147001208110f0913600120803021c0e60023080302060d61208b81f0211007
  | 7, 1, 1 => 0x120803110009af77c120803001409712080302112485712080302001473752120803001409712081f0211060079712080302110e71208a2020014137120803020e14207080302150014207120807030211007120803021c002071208800302110071208031168000971208030211151e7120803020014967
  | 7, 1, 2 => 0x12080c0288110070012080302161461208032d11008d712087d4c0200147231208030211897120803021100bd7120803021100bc712080300145109712087d032d11007087d0302110f2077e12080c02110070012080c020014612088e03021c0e75f120803021100712080302110e857120844028811007
  | 7, 1, 3 => 0x12089f0302110e712086102881100712089803021c007120803021c0091712080302112b91750120803181100723120803020d147bf120803021100712082e860211007120803be021100723120803021125712080302110ea070012080315140961208a30211001371208038800140971208030211061e7
  | 7, 1, 4 => 0x7c12080302111e752080302001420712081f02881100712080311c100097120803021c001470012080302112567c12080302110d72312080311003371208030211c00070012081f020014612080c0211002a712088e03021614723120803020e1472312080c11000972312080302112c723120803021c007
  | 7, 1, 5 => 0x12087d0302151477e0803b80211007541208030211007230803020600147120803021100c3700120803021e1460012080302341465012080302111575212080302110e78b23080302060077e12080302110d700120803020d14612087d030211417120803110e092077c0803020014207120803021100c27
  | 7, 1, 6 => 0x9712080302110f71208c4030211007120803020f1420712080369020f1470803021138002070023080302060f60012080311003365f120803021c00712080302110500700080302151420612088c0302111570803028800142070012080302003067e12080302110e700120803021c0f60012080302112b6
  | 7, 1, 7 => 0x12080211380013712088e03021c0f712080302110d2a712088e0302112b723080c0211002071208030211152070803b902110020723120403021100712081106000913712080302110f85712089a03020014700120802113a13623120803110d097120803021c5e0071208036902111571208a4031811007
  | 7, 1, 8 => 0x7c080311000920712087d030014097120803110e14097c712080302110071208b902110013712080302110e2a723088e0302060070803021171002078112080c021100712080302c60014723120803110e0970803020014202a71208c503021100723520803020014712088e03020030712088e03020e147
  | 7, 1, 9 => 0x12089803020014700120803024000612089f0302110f70803021106002a700080302111620612080302001491700120803110048652080302110051723120803021105700080300140920623080311060009712080302c81100700120803111e0960012040302110061208030200149e700120803110d096
  | 7, 1, 10 => 0x120888110009137120803110f0920712080388060009723080302110d20712080c8602110077e1208030238007080302110e209e72312080302111570012080014091368b12080302001477c81080302110e712080302ca11007120803021100c9723120803020014723120803020f147080388110009207
  | 7, 1, 11 => 0x120803c611000977e12080302110f712088e03024000797120803021c0071208030211154f7088e03021116207cb120803021100723080302110e20712080302151e14712089a031100097120803021115147001208030211056120803024f001471208030288380075212080302110075212080302110f7
  | 7, 1, 12 => 0x12080302060e14797088f03021100712080302061c00712088e0302111971208031100099e700080302111e20600080302110d206087d03020014207120803028a00147080302110e1420712087d0302111e7120861860211007001208030211156080302111c0020712087d0302110d75208030211002a7
  | 7, 1, 13 => 0x1208030211005c712087d0302117078b120803110009712089f03021c0071208030211002a712080302110f2a712088e03021115708036902110020712084c03110009723120803110f09712080302c81c0071208030211003971208cd0302110070012080302061e61208cc03021100712088e03020f147
  | 7, 1, 14 => 0x120803020e14517080302110020d07080302110020b275412080302001477c81080302110f750120803021514752120803020e14712080302116d007971208030240007120803021100cf712089c030211007088e0302110e2070012080318112c6120803110f14097120803b002110071208ce0302111e7
  | 7, 1, 15 => 0x120803b80200147120803021100d2723080302110f2070012080302111b6230803028806007d112080302110079712080302111970898030211002070803021100912077e23080302060072312082e0211007080302110020b3754120803021115712080302881c007080302110f209e71208038a1100097
  | 7, 2, 0 => 0x12089f0302001475208030200145171208030211061571208030217110072308030211009e712080302111c1672308030206002a712088e0302111b712080302060f14708030211ba00207080302110f142071208030215142070008110009132068b0803021100207120803690215147971208030200147
  | 7, 2, 1 => 0x12080302111c5670008030206002a6231208030215147088e0302110f207005208030200516120803021115907
  | 8, 0, 0 => 0x2312080c021100700120803b90211007000803a20211002079781120803021100812087d03a20211008001208030211380070012087d0302112c70012080311060009700b4120803021100700001208030215146001208030288001477c1208030288110080012080302001451700120803021100af7007c120803020014700521208030200147
  | 8, 0, 1 => 0x23501208030211008120803860211008580012080388110009712080386b802110081208a48c03021100812087d0302110600800001208030014096007c1208031100097947c120803021100881120803021100a08001208a20211001370012080302110e2070012080302110096712088c030211002080012080302117100700120803021100d37
  | 8, 0, 2 => 0x7c08030211002070012087d0302001470012080302110e1470012080302111c00712088c030211001480012088e030211167002312080302110e77c811208030211008b4120803a202110080012087d0318110072312088c030211008501208030211001481208988c0302110088b501208030211008002312080302110d712089f7d030211008
  | 8, 0, 3 => 0x12088e0302110e70012089a0302110077e1208038602110080012080302110f2070012080302880600712088e0302111c008001208036902110075012088e0302110087c120803860211008120803021100142080008030288110020712080369021100148000008030200142060023080302110600712087d03028811008000012080302111e6
  | 8, 0, 4 => 0x1208988e03021100812088e03021100918120803b90288110080012080302110f14700001208110009136008b1208030211007002312080302110f7001208980302110070012080302110091700000803110009206001208030211009e7231208030211001480012087d03110009712088e030211002088b2312080302110080012080302c611007
  | 8, 0, 5 => 0x120803020e1460000120803021c0060012088c030200147007c12080302110e77c12080302114a008b4811208030211008005012080302001477c50120803021100812087d03860211008955012080302110080012088e0302110f7001208030211060e712088c0302110600812088e0302110014800087d030211002072312088e030211008
  | 8, 0, 6 => 0x1208030211009077c231208030211008120803b98602110089712088e030211008001208030211060f700501208031100097120803021106001480012088e03021c0070012080302110085712080302881100208001208030211150070097120803021100700120803020014207001208036902001470000230803020600612080302111500148
  | 8, 0, 7 => 0x5012087d03021100800120803021115147007c12080302110f71208030288110014800521208030211007001208031100092078b1208030288110081208030211001451812088e03021106008231208030288110087c120803021100148521208030211001487e231208030211008002312080302001470000120803110e0960012089f030211007
  | 8, 0, 8 => 0x120803110014097001208030211002a712088e0302881100812087d03021100208002312080311000970012088e0302001470000080302110e20612080302888a110080012087d0302110e7231208030211002a800001208030211156005008030211002078112088c030211008007e12080302110070000120803020f14612089f8e030211008
  | 8, 0, 9 => 0x12088e8f0302110080012080302116800700088e030211002071208030288110090812080302881106008001208030206001470000080302110f2060012087d0302110f7000803021100142070012080302150014712087d03021100148002308030211002072312087d030211008000803021100209e7007c81080302110070000120803110f096
  | 9, 0, 0 => 0x80302110020612087d0302110070012080311000961208030288110070012080302001467c120803021100712080302110600712088e0302110070012080302110f61208030211001472312080302110071208030211002070012080302110e612088c030211007501208030211007
  | 10, 0, 0 => 0x1208030211006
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
  | 0, 0 => 0xf0ff250f4fe33aba493c000000a8bcf3afcc63bff124a7ff4633f0ff250f0fe00ccc9fc8ccc1f0aba493c544633a8bcf3aa8842a
  | 0, 1 => 0xa8a4938a8800857430c5577bd5a8bcf3aa88008f0ff250a0b800aba493cab0000a8a4938fcc63b3336037333e0fff124a7ff0000
  | 0, 2 => 0xaba493fabb9cfa8bcf18a88420fcffffbfcc63b545b6c35446330f00daf0f01fffffffff000000aba493cabb9cc3336036333e0e
  | 0, 3 => 0xe0ed250e0f80003000040339c4ccc9fc88881e0a8a4918a8b9c054430c0547bd0ccc9fc88881c0a8bcf3aa88420c8c9b48c8c1c0
  | 0, 4 => 0x545b6c3544630ccc9fc8dcc7f357430c50339c4b8bef3bb8862bfffffffabb9cc0f00daf0b01ccff124a7ff06030000000ffffff
  | 0, 5 => 0x57430c5547bd0f0ff250e0f800ccc9fcbccc1f3a8bcb38a88408abbcf3fab842f000000054463347410c44779d4545b6c2544632
  | 0, 6 => 0xf00daf0f01fcfffffff0339c40300004000000fcffffba8842a333603723380cfcfffdbfcc633aba493ca8b9c8575b6e757463f
  | 0, 7 => 0xa8a4938a88000efedffcccc1f0a8a493aa8800af0ff253f0fe03fcffffafcc63aa8acf38a88028545b6c0544630aba493c8881c0
  | 0, 8 => 0xccc9fc9ccc1f1f0ff250f0fe030f00daf0b01eef0ff250a0bc00fcfffd8fcc6300f00dac0f01fca8bcf38a88428aba493ca8b9c0
  | 0, 9 => 0xfcffffb0000005343044537bc4a8bcf3ba8842bf4ff6d3f4fe33ccc9fc8c8c1c0aba493ca0b800a8bcf3aa884083336034333e0c
  | 0, 10 => 0xf0ff250003800a8a4918a88000ffb6dbfff0000ffffffffcc63baba493fab800ffffffff544633545b6c3000000fffffffa8842a
  | 0, 11 => 0xfffffffa8b9c0a8a4918000000aba493dabb9cd545b6c3504600ff124a7ff4211545b6c357463fa8bcf3ab8862becedff8ecc038
  | 0, 12 => 0x57430c4577bd444596c244443257430c54779d4b8b693bb8860ba8bcf3aab842fa8bcf1aa88422e0fd250e0fc00fcffffbecc43a
  | 0, 13 => 0xaba493cab800ca8bcf3aa88000a8a4938a8b9c80300004577bd5aba493cabb9cfabbcf3eab842edcdbfcbdcc7f3aba493ca88008
  | 0, 14 => 0xfcffffba88008f0ff250f4fe1100000000039c0575b6c7574637545b6c3000422fffffffff4633a8a4938a881c8acbcfbbac843b
  | 0, 15 => 0xaba493cafb9fffffffffeff9fcfbffb7cfbffccffffffff0fe00fffffffdcc7f31002001100201ff124a7ff000ffffffffffc63f
  | 1, 0 => 0x7000850701d5efedffceff9fc1012003100603fcffffbfcc7fbefedffce0f800000000023380cfffffffccc1f0fcffffbfcfe3b
  | 1, 1 => 0xfcfffd8000000fcfffd8fcfff00400483040033f8fff7af8fe2afffffffabbdeeabbcf3e000000a8bcf3aa88028abbcf3eabbdee
  | 1, 2 => 0xffffffffcfff000000000f01ffffffffff8fe2affffffffbffccffffffffbffeefbffb7c000000030002703000f54430c1544211
  | 1, 3 => 0xffffffcfffffc0000000abb9ccf4ff6d3000000fcfffdbfcfff3c8c9f48c8c1e0fbffb7cf0fe00ffffffffffffcfcffffafcfffa
  | 1, 4 => 0xfcfffd8a8b9c0f4ff2d1f4fe110000000133a05fbfff7efbffeeecfdffa000000ecfdffaecc5faefedffcecc1f80000000333e0f
  | 1, 5 => 0x577bd50000000040033ffffffff4fe3303000040301c4000000003000f0000003000003abbcf3ea0bc00ffffffffcfffa
  | 1, 6 => 0xaba493ca881c8abbcf3ea8bc2adcdbfcbccc1f0fffffffecc5fa0000000abbdee0000000fcfff0efedffcecf9f0ccc9fc8eff9fc
  | 1, 7 => 0xfffffff544211effdffeecc5fa0000000fbffcc00000005442110000000eff9fca8bcf3aabbdeeeffdffeeffdfeefedffc000000
  | 1, 8 => 0xfffffffa8b808abbcf3ea8842af0ff250f3fe0fffffffcfcfff000000000339c4545b6c35f47ffa8a4938a8b808a8bcf3aaf85ff
  | 1, 9 => 0x30002403000cf3ff254f3ffc4ffffffefffffef8ffb78f8ffc8fffffff100603a8bcf18a8bde004004830f01ffa8bcf3aa8bdea
  | 1, 10 => 0x1302005133a050300005030005fffffff03000f0000000f8fe2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2ff000f2fe40ffe083c00210c001c73a00042aff00000ff1080f2ff000f2fe40cdc0fc0cdc9f0ffe083c00210c001c73a00042a
  | 0, 1 => 0x38000008ffe38c5fffbd5001c73a00042af2ff000f2fe40ffe083cff318c0000038000008323f03f32360fff00000ff1080
  | 0, 2 => 0xffe083ffff9cf001c700000420001f7fb00063b001f7c30006330d00fff0d01bffffffff00273fffe083cfff9cc323f03e32360e
  | 0, 3 => 0xf2e0000f2f840ffe0804fff9c4cdc0fc0cdc9f0ffe0800fff9c0ffe38c0fffbd0cdc0fc0cdc9f0001c73a00042acdc0800cdc9c0
  | 0, 4 => 0x1f7c3000633cdc0fc0cdc9f0ffe38c5fffbd5001f73b00062bfffffffffffff0d00fff0d01bfff00000ff10800000000ffd8c0
  | 0, 5 => 0xffe38c5fffbd5f2ff000f2fe40cdc0fc3cdc9f3001c038000408001c73f00042f0000000000000ffe08c4fff9d4001f7c2000632
  | 0, 6 => 0xd00fff0d01bffffffffffffffffe0804002104001f7fb00063b323f03f32360f001f7c3000633ffe083cfff9cc001f7ff00063f
  | 0, 7 => 0x38000008ffe0ffccde9fc000003a00000af2ff003f2fe43001f7fa00063a0000738000028001f7c0000630ffe083ccde9cc
  | 0, 8 => 0xcdc0fc1cdc9f1f2ff000f2fe400d00fff0d01bff2ff000f2fe40001f7c00006300d00ffc0d01bc001c738000428ffe083cfff9cc
  | 0, 9 => 0x1f7fb00063bffe3804fffbc4001c73b00042bf2ff7c3f2fe73cdc0fc0cdc9f0ffe083cf2f94c001c73a00042a323f03c32360c
  | 0, 10 => 0xf2ff000f2fe400000000000000ffe0800ff3180fffffff00273f000003f00000ffffffff00273f001f7c3000633fffffff00273f
  | 0, 11 => 0xfffffffffffffffe0800002100ffe083dfff9cd001f7c3000633ff00000ff1080001f7c3000633001c73a00042a00007f8000038
  | 0, 12 => 0xffe38c4fffbd4001c7c2000432ffe38c5fffbd5001f03b00060b001c73a00042a001c702000422f2fc000f2fc40001f7fb00063b
  | 0, 13 => 0x3c00000c001c73a00042affe0838fff9c8ffe0804fff9c4ffe083cfff9cc001c73e00042ecddffc3cdcff3ffe083c00210c
  | 0, 14 => 0x1f7fb00063bf2ff000f2fe40ffe0800fff9c0001f7c7000637001f7c3000633fffffffff37bfcdc0838cdc9c8001c7fb00043b
  | 0, 15 => 0xffe083cfff9ccfffffffffffffffff83cffffccffffffff2ff7ffffffffcdefff0003001000201ff00000ff1080001f7ff00063f
  | 1, 0 => 0xd008c50d0195ffe0ffcfff9fc001f003000603cddfffbcdcffbffe0ffcf2f97c0000000321000fffffffcdeffff2ff7fbf2fe7b
  | 1, 1 => 0xfffffc0002730fffffc0fffff000007c3000033f2ff73af2fe6affffffffffffffffcf3e00252e001c73a00042afffcf3efffdee
  | 1, 2 => 0xfffffffffffff00000000d0080ffffffff2ff7fffffffffffffffffffffffffffffff83c00270c000003f00000f00030c1000211
  | 1, 3 => 0xffffffcfffffc0000000ffd8c0f2ff7c3002633fffffc3fffff3cdc0f00cdc9e0ffff83cf2ff4cfffffffffffffffffffafffffa
  | 1, 4 => 0xfffffc0fffff0f2ff0c1f2fe510000000321000fffff3effffeecddcffa00053acddcffacdcdfaffe0ffccde9fc0000000321000
  | 1, 5 => 0xffd8c00000000000000ffffffff2ff7f0d008040d018400000000000000000003000003fffcf3ef2fd6efffffffffffff
  | 1, 6 => 0xffe083ccde9ccfffcf3ef2fd6ecddffc3cdcff3fffffffcdefff0000000ffd8c00000000ffd8c0ffe0ffcfff9fccdc0fc0ffd9f0
  | 1, 7 => 0xfffffff00273ffffcffecdedfe0000000ffd8c000000000000000000000ffd8c0001c73affdceafffcffefffdfeffe0ffc00213c
  | 1, 8 => 0xffffffff2ff7ffffcf3e00252ef2ff000f2fe40ffffffcfffffc0000000ffd8c0001f7c30d06b3f2e0038f2f848001c73a0d04aa
  | 1, 9 => 0x3c00000cffff804ffffc4ffffffefffffeffff838ffffc8fffffff00273ffffcf00fffde000007c30d00b3fffcf3afffdea
  | 1, 10 => 0x32230053232050000005000005fffffff00273f0000000f2d840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 212 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 212 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 212 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 212 then wireAt i else 0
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
  | 5 => 35
  | 6 => 661
  | 7 => 1463
  | 8 => 480
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe9b5695ae525707ddd524008c56d92f5c55173eaad5af5819f6c46a39a2f426794e12b229331deaf8ed1a01b8b566f7a8029e1d77f816f4670a7b28d706025fc5f81a72c53febab251ea66be4c91fd3749f009794853a3423b6fc399377d550c348213f73301cccb28d7f3c023d29e1c209b42b8208ed0501d3171bf15c4b44411d3cf730e67333c02839e9e
  | 6, 0 => 0xdb4f6d00d2169970d08cbbf0caf27c10c5682b70c190d3d0c06e40b0c05aa5d0bde5c360bd3cf9d0b733dba0b3c9f000aeb2e650ae213d90aa1a23b0a7f7b200a3e7ec40a3769660a247bf20a1907b609fa4f0909ee8861094b076b09213d8509134cc808a3bd5d086f7d2c083bee000804782a07f2884f07d0354107c5248b07c45d50076aee6107029dbb067b17ac05fcea2e05b1723c05a7dd0b0576c92504da20140462e135040225c903df1df803b2257b036fb92602e770c802e58f2b02cc58aa028d918e0220f75e021284da021246c7020fa87901dc4964017cc18300bf18a70090f86400896328006f9cb60068a47a005988590047f9ab00332080
  | 6, 1 => 0x1ff2102c1fd8225d1fd528dc1fbeed5e1f9759a01f8cc1021f72ef591f4de7071e8bc8641e7df9bb1e1dd8531d8f01b31d7e9edc1d4a39ee1cf8dd4c1ce1e0191c69b91f1b9e21181aace10f1a97ec0a1a8b68771a8610df1a6e126419e8c26519e3c15719ad922c19a4c687197e5ef6197d809b19623c73195c3283194c9c221909367c183152c917907293177c24c6176cd045175706f2174e6e95174206ab163ee16815bc7c0e157f9bb81508f45314a49e38147dc1b11367f68f134452dd12d0d97412c970241257b2d7125590d91238090c11ac3f7d103c2c9f0ff46ee00fcd72550f76a6b90efd143c0eda8e100eccb7400e49ffdb0ddf36750dc001ce
  | 6, 2 => 0x33c10113339958133387c5c4336ba6b9333471313326a9ad32f45bef32e12d56320bcd8831f9a5e831bf7a59317f201c30e19feb30a7b3af2fd2dc832f7059432f48646c2f28a87a2ea6c05d2e3b593d2d80ed182d31d9fc2c9ef3062c89fdaf2c7eb5032bfd54cf2bedc5d12bb6b2682ba9dc9c2b6a58a12abb4c472a9bd62d2a2e5337298caa2529708b1a296c5c45295ff3072946a22928b6813f2838a0e3280fc4af27bd942f27b77523262a2712253e0ff124e339e423f5173423ef3fb923eebd2723a42b1a2352dd6822bc3e9b22b4741e22ae957521f40ce021d7edd5213eb94e20fe054120e3093720cc838020c3fe2c20a7df21207419032058df9d
  | 6, 3 => 0x45879204456b353044c6f80a44a826b8449ae132445f70d444193866440dc62843aebfc643a969654358d5ec424b10224236a39b42315e2b422ec186418d3bb6418260784120586640a68c9d402e566140236533401fce323feb21e93f83c2aa3f051d323efbf0ad3edd03cc3ebb78923dcc21b53d6f0e783d6089e83d55c31d3c880b353c80a6b73c307b343be370b63bcc4b8e3bbf824e3bbb587e3bb02c833b5e5e223a842e223a151ed139cae74639438b483932ec5538d4e1af38c2cc7738b023dc388cacc0387d608537de084937d8fab5379a7acf3776c27436b35ea836499911362ebbd635a3f75a351c808c34d2303d34b0c9a33436e14133d88edc
  | 6, 4 => 0x5627b54e55ae2da6557e24d6557b785e5564cf5e5543cca054aaacd3548e8dc85488f0e5546d11865467015e5430ea8c53ed5d7f5261cd5d51551b20514f012250e44819508cbf0e50873299504717cf5046472550159e94501490da4fcc0b1b4ef442cc4ec0e3b74ea2d9684e2d34a14defcf834d8f00774d7fed4c4d0d8a934cabab4c4ca1b97e4c856c514c5aacc34c4a84764c26e7084bd1e4964bbcfe6f4b71e72b4b6882954b0b17e04af912854ab7b0964aaef2854a88dd784a41375d4a17fdbe49e243a748deb8924893bc1d48893a7a486fc24d4802432547d0ab9d476b24b9475143a246bd5f234671e38e45cf129245c4616d45ba1d8d45a84262
  | 6, 5 => 0x7246429671ae9d7570cc5de270b2846f706fd117703777bb6fc691696f866c546f2ff7ab6d91a89e6d76dc0a6d601cda6d27aa256cbcbcb06b6b7c496b38251d6b23e49e6a206cae69eddd4269904ec96988bcc369742fbe6882bb6b6843b7b067bb5db46778f3986752acb766ad06a56606f815659e31236572872262facecc62df42bf62bcac526298f3f76264360b61da81d361d813c061c65e356133b4d260c081b760635ad25fa1b2065f19c6fe5f16df6a5efac05f5e836d345e1a5bde5c0700345bf4fbf45b730a1d5a928ac65a6a95ef5a1008f8598ad6ed58f6254158bcfd235803963e57c42dad5738c896571efd5156ab4506566049e356303852
  | 6, 6 => 0x89c7895789a720b089655ea389521f458934036e88daa89388a9c96b885cce5f883db4638755af518694fb5e867b847d8663a04b86496ea784bd950884ad087084acbde3848ea6c084003a0183ca7a3e8373aa1f8325c7c182f225d882ddbc4b82d62f53825afa19823172d88203e7a681aa086c81513246814aa0ca80fc4ef980ade230808545538056590480549b337ffabbf97eed42a27e831d757e01281a7da137b97cb54f4b7c7dc9d27c7132a57c60469e7c2cfebf7c1884a17bc583277ba9641c7b47b9167b077f487a8bf7257a2fa2927a21c62f7a16744f796e980277f19c7977d890fc77c8fa8d77944ff476ee1dcd742df61574297a2b7382d5ee
  | 6, 7 => 0xa334fe9fa2604e4aa177196ca13654719f64b6dd9f5027989f4babae9ef4993b9ec89f899eb63d339d862e7f9d454cc89d32d2099cea49f89cc4a53f9c3b77659c0c59cc9b8cdba89b3c76da9b11cef49a64879f99fcfa179950f83398aefb3b989e508f988497d1979bc9e8974788b39568301f95614ad394e3193a9436e1fb93a4b7de92ff5b5492dd8f3792dd772b923f035191547fea912e4234902d5b0c90113c018fec816f8fa533778f9e4d1a8f586c5a8ed5fef58ed2c2498eb839138e0bd8058e04f2b98d830c3a8d5158ef8d2a1b628d07ff868c3caad38c0b847c8bcc4db38bc19e1f8b7e7e938b02f4388a5915de8a3f14668a34f76c89d05b23
  | 6, 8 => 0xc7253099c6769c01c56d92f5c42cc39fc3db65b9c3d12cbec30a8e43c2d474bfc24bb30ac18e4d32c13e56cfc060a091c03ccf44c025b034bf17495cbf113934bf0798c7beb6384bbe1fb40bbd2750a1bd059cf7bcaf1c49bb67b744ba7642f1b8c1916bb8a2977fb8838ba5b8087ef1b776d273b75e7c51b749d50ab72db5ffb5745d20b52dea87b4879026b46c53b1b431d2f6b3e83cd1b32936e1b2f6302eb21eb77db10769c6b092519eb06e9943afc1085faf471330aeb1faadae95dba2ad7913a2ad2e8621acd8e296ab99d814ab788a87a8fc3611a8bcff48a8403b3ba74f3042a6ff2d7ba6ea7df4a66f7140a6561038a61cbb88a4b48c3ba40397a4
  | 6, 9 => 0xef4c7be8ef44e89def3b0e1aeed16f34ee0b3347edf6a642edec7a55ed0f2146eb03f5d0e9dca853e90a5420e8f5fd1be8a533a1e56b66bee4d4de3fe450b990e3d70c28e3a08676e1db4092e0b33483df312055de3480bcde1861b1dd82b20adc7540ecdc07e931dad8f9dcd9fdeee2d8ef880ad84ce371d7533556d70b3e70d6bc0997d44e819fd41e6794d3af67b4d3a915aed3898864d3315ec6d32e08fad20caf77d1ee4dc7d191a2c3d17841bbd1734113d1424602d0fb6d0dcfbb1331cf6ae6fbcf321572cee881f9ce2f3b1dcdbbce3fcd393586cd1cee91cbdc9ba7cbdadb09ca85d20cca6edb80ca5d6c58ca58b31cca46d7f1ca1b1d52c8feba85
  | 6, 10 => 0xfee63a2efe539049fe4e5997fe2195f3fd03f230fcfadf1bfc42960afc02cecffbc6ce7afba0428cfb3e8495fb301086fa5b3988f9bd7ce9f94426f2f80adb2cf524d58ef3ce8d3af36996e1efbff551efb168d0
  | 7, 0 => 0x7656877074e33b207493bb1071ebcc606f7db6a06d1977a06d133fa069c91820694c235068d4b130686757b0674bcee0672c3e806465de50620bd3c061d2a7705c6c8a205b8ad5a05b2eac505ab6a77059bca5b055450540551f2ae0544cdf60529ce7f0524aa2c050cdc2204fa6d9d04d4175504b7811a0499b2c1047e8d15046f3483043d33b90435ad8f041cbc3104104b4c0405c08203e8aec703dc30aa03afd081039a82b70335143e0331cac60330158a032aa7e102e770c802d338cd02a36d9d028e4848023de7c80212a70a021284da01d838ff01c75abc01c0e860016d7b82015f401001271ba701189fc600fb7f9100ed33c200bcc889001528ba
  | 7, 1 => 0xe0b84730dfc2c400dfb61f70df47cab0def65680ded9b600de5c3200dc5d9140daeef0b0d9a8f580d6a41550d31a8270d11308e0cfdf2310c9e3f430c8fcf4b0c76b2fc0c4ef20b0c3025590c2ff16d0c26e5a30bb355150ba8a9e60b70e1e80b66943c0b56d81a0b2d9dd90b2284d00b0d46330ae8e6460ae4e73e0ad79ab60a9cd3050a75aa570a5db90d0a5a9dcf0a5388710a4a18090a3a77c00a2df8fe0a2632930a1c88f40a0aa76c0a01adfb09dbbd9309d0162a09ca1cde09ba7b66097f4255097df1900971ca1b095537f908c04d1d08ae6dda0895d519088b9c370883b66b087d456407e5086e07c8d1c207a1618d0798ef0d07983db60777a26e
  | 7, 2 => 0x152b3c7114b7c4bd14a63cdc145fc26f145be6f1142837061425a526141f8fdd140370d213fda56313f1bd2713eef65413e81e5613ac2e7a13a6654e138bc72e1383ce791357233a134ffb8f1345c7c5133bd6551332ca01132f6d1512e220cf1288b04612824bf11280a9ed127d3d8e1229b7271218d9d3120fa99e11ffda5911c9fc591182c6e91158bc8d113c00b6112ec5f51117f30010c9a57610c7913810b35790109959ad108cbea210873aff1082e40b0fe704c20fe6a8890fe3bfab0fb172a50f9f8c4e0f7d0cdf0f5e8c8c0f4449ac0f232de10ed4fd100eb15efb0e8ac5720e62c7b30e5b61820e5684bd0e4dee2b0e499dbe0e46a8a80e41de8b
  | 7, 3 => 0x1c75d1aa1c6ef0421c6347031c54452b1c02e4e51bf541bb1bf4b44a1be6c5da1bdc203c1bdb1f341bd07d241bba40231bb8628c1b9b06e31b8f4bc21b5aa7ce1afbbe891af0de741ac9352a1ac7ece01a939d131a28899f1a2448241a0a201f19ed676819e4b47719c8956c198257a319729319196c97d41967d05019324a8918f4e10a18e03e2118b4aa2b189ff9a3189eabce188f0b2a1877b4071862384b184f7051184d71d417ec8ed517a629521788ef501769b9701747ce40172babbb16d1054216c755071656f99b1635ced6161328e015feb92815ebf2fa15e3d4b915e38e4f15d79409159e41e5159b56a61585b98815822a4d15613a26154ef378
  | 7, 4 => 0x260c457a25fd7cc625ebd67325613c15254920962547df0e24d5ba0324c4815c242c1bf223fdfadc23efb98523e4b7822371f15e2363757d23450ca422b0f35f2293a292228925932223c7e6222383cc2217f0e52216ddc2220099e721da66e821cdfa6821701c6821677a512156469b214d3e85213b82992112506520dc7ec920b6d8282090380e208cb324206d00e3204cfb9c202df90d202b40b22009c0211ff253b41fcef5c61faa0aa01fa9b9161f90ec081f2f304f1ecad99b1eb80c511ea7e76f1e9a33da1e56cbc31e4df89f1e1b2e8b1e05f2111df400891dd645d51daf8ff81d9ebe2f1d64beba1d1a31a91d0839f91ca711891c9476741c92106b
  | 7, 5 => 0x2f8a59b22f843a0a2f7e29e22f244e602eff80e52ee6a1a12e46958b2e2cb24b2e1f778a2e1d68462e11824d2dd5e4112dcf806a2dba570b2d930dd02d727c8c2cfda1512ceb381e2cd48a3e2cbb12112c8171932c60eef42c13df762c05dd8b2ba5e1162b8962062b58942a2b56f6542b55b7142b3e9fc02b375a3d2b32a9b92b3290202aff1c0f2ae3339f2aca669f2ac1bcd92ab0e0152a8e79e42a7f6c962a71ab6e2a5af2ea29dea6c329bfe79b293af7802935e746292d555f291beca4291247ce290b947c28f2496d28c3a7c328899da9285294d2283bdc1f282ec36b2817f98f27c003a92726dd4726d096f526b6092926ab2cfb26144d36260c6892
  | 7, 6 => 0x374bf4fe36831daa36817d763651a62f3622fc1e3620a03035db239335ccf2f835bf048835b6e27935907712358f846f355ca943354c0f9d3545db6c35389f9734d143a234c730bd34a173d8348ee9a3344a6165341d22bf340c055d33f8bf9833e9102333e033d933d8322e33b8069c33b3dc6c33b2c29e338c9ad2338b14573342c8b8333fecef3326806b33102a5c32f45bef32e95e9632d4864e32c4810632c2068732887c6f3276ea7c326c5d643260b7ac32534cc33233f9b831bdaf9d31af17ac3196ee713142eebf313082ac311656bb30da716d30c9794130b5147d309c69a1302f8f99302a0ae33027f26830106e572fd90f922fcef3112faa7f83
  | 7, 7 => 0x3e9204e53e682fc53e51fe3b3e4f23393e4191e33e2424c43e192bcf3de6cc3b3dc8296e3d5db2783d4d45463d1bf2473d1bc8603cfa499c3cec2ddc3cdef75a3ca233863c83af333c7eb0e93c7bdb083c5fea2a3c05e1c63be9c2bb3bd23dc43bbb8b303babd8623ba453603b6671ed3b62a3043b1fa0fa3af694ca3adbcc2e3ac9ad803ac456db3a99cd023a8e31643a8927f03a8916763a842e223a80be0f3a6372fa3a57ddc13a1fbb5339f6081139bb472c396aadc83964ff5d393591f539172b0f38fe2d8738f9f1d038c12eb938b5aab53899b8e13893beba3865c14c382d8f7738168c593805db1037f723b837f1618c37aba67c37808de0376a4f69
  | 7, 8 => 0x47c9430c47b5fc02478a6e5d477676ae46f3f1d646f2aea746da15bd46d9577146bd386646b099304653b4374646e00c463a0f17462698db461df00c45f3d85945eb319d45d63c9845c4616d45b5ce96459ded53459d1a4f4561370c45256a4c451526ee450f98eb44f51e4f44efaef644e3171544d5ebfc44b0b53e448b58424488eff644656a0c4417128d43bdd24743b434ec439e6af1433fa33f432efcf8432629ee42f9159c428beaf34281d5514266f78e424d62df42334ca541eec1fc41deef1b418491fc417ae7e7412fdea840ba3bb340836ba940811af0407124fb4046e1d3403960b7400633024000425a3f9fabee3ef1fe203ecb0bdd3eadf8b1
  | 7, 9 => 0x52368d0152084b2c51cea8ce513f899f513eed2851367eb950fcb6f250f4e59f50e99bcb5047ce8950429db55000697a4fcc0b1b4fc4320d4fbc89ff4fb750c94f24ab4d4f2308104f09552f4f06e9054ef588884eabf50f4e93c98c4e8393474e5aaf8b4e40162e4e3c11704e10be834dd324e24da74c4f4da171e74d8562b44d2946794ccf2af44cba213e4cacc4fc4c74d9df4b6f2d1f4b4480574b36c4a04b2fa7b24b2cafec4af127494aee95694ae809a44ac781234a8e4a264a0a94454a04c69849d837ae497e8ab74973186348eca8e648e93b5348e1bced48c22d9b48ae4b264887d501486b9cc5484a6667483be767481bdd5b4804f0f947d9b37e
  | 7, 10 => 0x5afb41155af563e65adffc4a5aca5d735a86b4fa5a5b59785a50936e5a43bca95a10c59a5a08d32459cb464e59a03a3d5992e51b5943b16558c2ef5958bd7e3858b5a95e58ac94e158a7d39958612ef158543af75852a2d8580aba2257cdbfac57a0789d57323b6f57106ce856f51c3656f3747f56ab9389563a3637562c12685626438a55fd98a955f8209255eaa36555ca845455825803557b785e555672e1553eb09b5539a68b55073dee54dd9363548e179a5478803b546d11865466d4b0545cd279542a9fec53dc75bd53d589f4539e25065396465d5394105e535d66b753561912534cfb7a533d603a53272c7c530dd6955301c4ca52996d6752490eca
  | 7, 11 => 0x6541ecd66527640a64d9641d6487dd9c641c235363e3603c63d45e7463ccaf2163bbea6463b6fb1763a5592a639d7a816397fc726354dce7632afeaa62d8cb5d62c46bf962bc2e5c62b5130262a89ff7628c80ec6245d479623567bb61b265a161a59074616dfee3610981d060ed4a4f609ba710608a602b6088d7de606e412060656e9f603a302e6014076860027a1e5ffed7895fe54eea5faaa4325f83829a5f66e6445f16df6a5f029dc15f00935f5e88f3ec5e7bfcba5e7af2565e38bf355e325bdf5e1f89135d9f04085d2a124c5d16f8cf5d068fe35d017f515ce560465c8704475c52b42f5c4850ef5c38b4025c2c90b25bae02ec5b9966485b212d61
  | 7, 12 => 0x6df1abd96d8dd8eb6d1b550a6cd1684b6cca26066bcc8d236bbc1cf26bb38dc86ba34c736ba0ff156b9ca6a46b8cbb396b408f3a6b3af8516b3017626b2e708c6b2864856aefe1a56ae8dddb6ad963c86aca05646ac5e7666aa9d6126a8db7076a7bb2e16a4b76f66a38ec4f6a2f57eb69c1909169be6e3d69904ec9697bee1b69742fbe68cdc73668a3fc9b689eda76687c0e716868a6b7686021f66856249867d44f0c679e3ab8679c4559679b211f67821bad67767087676ae4a9673d759c6722ad0066f87fdc66f46f4766e46e6666ce09e56699c462667cc29c666254656658320f6625159d661bbe8c65fdfdb165dd7ad3658fd573657a0f44655c4e5a
  | 7, 13 => 0x788a7b697881ab04786dfc59786a66567862d68977f91bf477dbdffd77cbd182772fdc7b770250fa76d0c1e376bbf7e376abcfae76a6eed2766a83c4765f42f5764f73f77601dd5b75c01453755e1631753745407525aba97517258974fb6bb774dd2a1a7480d247745b7d8973e5a4f8739d6ef2736b23c9734c9f76732cb95173286417731d845a72f0dfcd729b2e0772800926727f3775724243a3722f6230720d40d571d3a02871afb5527175e5ba711403f870e8ab9670cbec1270c1f59770bef8547098f8c170827fab707543f16ffe82386fc2e2136fa3a98d6f696a4a6f658ee36f4c16b66f2eb18f6f1f7e7a6edf7c9c6e6656486e3433cd6e238d18
  | 7, 14 => 0x865f7def85d1b7bf85b1d8b38577d8858574e55285646c2b8515b8cd84eb872d84c9277b84135e9583e520dc836650848341e6cc833dca22832ceba583240ce48315c73282c9e5be82b6236a828f2ba3828ac9e3827719248236f38f81957b35818013a7812efbb8810cd4e880c51009806943d1805bd80e803070bd7fc8389e7f8349fe7f6c93bd7f4a638f7f348d087f18940b7ec9c7b37e9642097e5eb0787e3008187e151cff7dbb9eea7d9e80da7d8d73d27d87996f7d0f3df37d0c8cbb7cb55eb97ca027e27c9f7e7c7c8d51b07c3f68397bd6da417b9edc3f7b8acdea7b3657e27b103aa87acc1eb87ac9b1e87a889f547a1a79087976ef16792ecc97
  | 7, 15 => 0x9350940a934ff48a934f2dc493384e8a9323bdfe9304aa3492f9ae429244de839242763791ecb7d991aa43b5917d698590ffac5690eb9e8f90ca31ab90943691908305449061903f9045130b900e35ef8ff0a8ab8fa4fb548f98755c8f533e868f2f8aec8f215ec08f1a9f138ed3aa658ec351418ead3fb68e5910f58e46ca478e26e5f78dff31bb8db72a9c8d7aed198d6805fc8d10f3898ce4dcad8cd297818cccb12a8cbb13f68c9030668c5fd6378c120b358c095adc8c08a97a8bf682a68bd60d088ba1dbf28b33bd8c8ac1d3288aa5b41d8aa2abe88a1656d289fb74e689bf680789934ba9898c341e8941ba96891c294588ddb23a873c288b87200980
  | 7, 16 => 0x9eb1c3c19e672afb9e4ff7719e0665df9deb9d439dbd5f8a9da9a9399ce503cd9ce2885c9cd5fbe69cd1e6d59ca6bdbc9c89e5a99c5e759b9c3461a49c0945a09bee1d959ba8ca2e9b9190b49b20b9ad9ae513969ab8455a9a9d4eb79a8b9bcd9a7e256799ffef88995665509944d26b993e76f198f04ae198e6362d98c6cc95989a6e7d986e80b79836ef2697fcb4ff97d1cea7977eaf29977950e9967edfc89677bd2a9662c0bd96134b2695cdd5a6959ee858956ad3289556175c95546bd09553881e95522fc3954c1bfa954a07bc9522500394ffe11f94e8795694e3c21494acc9529492ddb294726a86944134c793b65796939c8143938d5b47938b73e2
  | 7, 17 => 0xab49c28aab377bdcaaadf602aa820f7faa6e8fe7aa6baa8ba9ce7a41a9c34916a99fc019a9925c3da980e1fba977f993a9374e82a888922ba84a90f6a7ca4bdba7c25965a76b4f4da76199bca759c07ea7352dc1a73369e3a721479da715035ca7070867a6b0199ca699bdbfa4b7b929a48138d5a4755945a427599ba39c9fa5a3902ddca383bf56a375a935a33be304a334fe9fa32d150fa2c26954a2afbb17a26b8c33a24ec56ea23d3a6aa21667e8a2066a62a1c22db6a18ed7a9a18b31eea14f5298a143ec0aa13530fba10bf6fba0f8482ea0e18795a0ba2447a0279c93a01eb416a01d9d3aa0086c999ff272839f67cab99f1dec7a9f0c24059ed42a8b
  | 7, 18 => 0xb7a8f6efb7a17b5fb79ae05fb7794bf6b749d50ab737b8cab72db5ffb6e02c80b6c40d75b60faad9b5e1844eb581834bb52dea87b4f8f85bb4a3af31b4566415b40a363cb40748eeb3d1d119b3c24a54b3842a74b3686ebfb34d471eb2e0ea4bb2a00218b28e70d0b27d87b3b23ccd8fb1b90588b1918fb0b1838f47b1612315b1518f97b13f7f39b12e1caeb0f3e942b0c810ccb09a0a08b00c731faf3327ccaf2bc6ccaf2022c0af0603d3aedd696eaeb1faadaeacd1bbae463bb5add854edadb15d26ad9e7681ad9e6328ad74bff1ad4fc582ad480b68ad09eef0acfb41abacd6670dac3bf529ac203c81ac08012babfc5aaaabae6199ab94a992ab4af440
  | 7, 19 => 0xc7190b10c69e7be3c61b1e54c5f87b2fc5c197f6c595eb9fc53b428bc51c6308c50fba8ac4f17c22c4cf2a05c4cca2acc4b98e87c44c184fc40a10d2c3ed4bc9c3bb639cc3aa5cb7c39e49b8c38bd864c35920a9c3101f35c2f4002ac1ea7837c171ea6ac124aa0ac0df4715c0828f42c07848dfc06c393fc0448186c03dbb26c025b034c00f909ebfa61ebbbf949c09bf4b8b06be5a800dbe14a030bdb59ca2bd16353ebc4e049dbbdea910bbce6b82bb9f5d81bb742655bb6bf353bb067030bac09e9aba47a138b9f5dbe8b978f1bfb975a333b95bf854b949177ab93c22e9b8fa157bb8e7f6cdb8b4c543b8997bc3b8388016b8111ef0b7dd4579b7a8fcb2
  | 7, 20 => 0xd98f9349d96c09f3d8ed43cdd7a0e62ad78489b0d71e836ad719f753d6e2b88bd6d828a2d69f69c9d69eb6ddd5d51448d5a576d8d4da1c51d4d44b3ed4847d5bd43a869fd3ff0dd7d3a57e94d35d4250d2b65212d2a6e32cd271ba71d257e8b9d2559b66d228ce82d1d4b423d1cce4d6d1bac628d1adc1ced19460c6d1816841d06fa9abcfd9eaaccf6ae6fbcee27a34cebed128ce7e9b12ce5aae32ce4ad0efce317d5acde49ad7cdb8e0f1cd52d7cdcce6e03ecccc8a9eccbf29a0cb914436caf5ba38cac05273cabc859bca546425ca4926caca38bcfdca06b25cc9f8ee7ac9f3d846c8f8b2c0c8bad4eec885a4f9c8833829c87c4895c74f6e12c72a8082
  | 7, 21 => 0xec15bfe8eba52384eb9304d6eb5feca9eb03f5d0ead8cca8eab44034eaa78c21ea982129ea4ae76ae985868ae9060583e8d7ce25e8bab8e2e8614119e85a7ff3e8336057e80e1a5be80761dfe7fd753fe7729b76e7703620e731742de72c0a9ce72b167be5ae65d4e56b66bee45e546ce4386609e41c46fee410fbabe3245969e2d0f16ee22ca416e1e47322e057fc0ce03bd2b0dfefc40fdfe94487df6ad04adf138139ded551a2dea768b3de9849e3de83b7ecde4dbcd2de3480bcddfe994cdd8fb99fdd4c907edd29ad5edcc2d6ebdc8e32f7dc7a461adc6bdf6adbff3966dbea424fdbd29b3cdba270bddb3dab48dae3d806dabcacbbd9fdeee2d9c3afa4
  | 7, 22 => 0xffcbdc73fef2921bfe6faf54fe5fe604fdd88395fd224669fd1304b1fcf6e5a6fc02cecffbb252fffba33aaefb91db2efb50f6a5fb2e4632fb2ad608fa25ad8bf9f57b6af9b5e0ebf9208f7cf7eebc21f6f0fbb0f6d937f4f66671a5f5373f08f4d2a7daf48e01d5f3a1f4fef165d328f1350785f1232c5af0857a5ff03e948befae6c75efa360c0ef7db586ef37a9a1ef335fc1ef2c4c96ef102d8bef04ec8eeee8ad45eecc8e3aeea663e9ee9b0dd6ee28865dee12c54dedc1f2daed7dc820ed2d3eceed27dc13ed26731fed0525e3eceb1d3bec7cce0aec20b13c
  | 8, 0 => 0x147be17a144456111439cce413ec0a3313b478a212fd05a512d88d1712a036a6128177ed126f593f122bc8a911f546a611c9fc5911afac1a117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce109989db108a8de8106602d20f970d4b0f1c517e0ecd7e060eccb7400eb2ba8a0e62c7b30de1f81f0db6ae630d2c2e290cf6d6570cda57470cd4669f0cd29d6b0cc838990c5bdf350c11c00d0bedd9ed0b203b970b15b6280af1fed60ae213d90a9f6c030a5133e109efeca509d69a71097037230907828d07a389060790ca2a07852a5a07695452075d3abb06940e550451cc9a0426a5410346c6ec020fff7e01737d8800f26ece
  | 8, 1 => 0x2ee5f83b2dbb214e2ccf19132c9d909e2c33b3742b7a0cc62b5379482b384c952aa95048292e66d928f2496d28a5bcb427a4a97827928aca26c74c062639e61125e008592563fe192547379b24c639ab24ba3ed624923197241a19e723a42b1a2238b79e2232fccd220a9a9b21d460ea20c3fe2c20bd10b4204508b51f96edc61f505e561f28e87e1d43fbd41d42c60e1d0c61251c91f0b51c7f660e1c75d1aa1c3bd1d81c02e4e51ae554351a51558f1a3039c419e4b47719b15e681983ef5b196926bf194eea6e193ae906186b8f5c17c2485d17c02815179ba568178866951742223f172371541703b38d169f5cd916629d12161ad83314f312d414c25be7
  | 8, 2 => 0x46d9577145d1eda1455fb1d0452bb7f644d38feb4433319843cc4196436b49e542a809fe41e4c45341cd32dd41a234a6417604ab40f62fdf409f8ab4408d44063f643da43f521ef63f1911403ed6aa253eb72f933e0800243da3a9703d9f9c853d41059b3d0bb5b13d084ce73cec2ddc3ce83b323c8ae61d3c79d3023c5cd0913c05e1c63b8834553a9cdd1a3a4a87f938d4e1af3860df7e3818317e380b1a5e37fc88ca375c328c36fa74a836209e1535e8537e35db23933578c84e35736564356a86a3352b3a5934bd92e333c0c9003387c5c433833edf327c9e7a3265f7993263f9b831b30d7c315f0dca30a6803d30797d6f307681d72fd3ed912f55b7b2
  | 8, 3 => 0x65962e4f655e0be164bb1a686438425e63ff7f4763e020e463d8096f63ce0236633a6301630363cc62a89ff7619f6a4560f5b6426091d258604bbc7e5f938c875f8e85275e4e7aea5c6ed33a5c6c86d75bf8a09c5b7badac5a910ab55a24f22f56c7b29456a65876557b785e5516b86d54bb116253e32981533d435d532b31af5325690852c6dafb526f455b52652dd551bfab7251a2f1b55164663951529dc450ba5f8b50a840dd5046c4424f85907a4f1c75a54f01e97c4ef5be6c4def43ed4dcff4e94d2e4be94cfebf194b8b4c2a4b43cfa04b0d46544a258bc54a0c99e049dfd61948be36e9482cc71147e5621747aec13b479295b94749554c470ecdb2
  | 8, 4 => 0x8cac4f718c5ba5cf8ac1d3288969c355881c49d687263362867440dc8646d6de85a3bc0f85823cea84fccbd184135e9584013fe7824f20f6816c4ed88129707a8128f3f38077f7197f2d59fd7e67abc27e2a903d7dd7bdf57d55c27b7c40e7c27c3a52057c1b05047bdc910e7a7938dc79ff8fe97937382478e4f5a276abcfae7673e45e764d3db5764401fc76374ac77596bf2d74e1c74f745985b373e927a173be14ec71e3fb21719204c570227bd66f1f7e7a6ea16f056d42739e6ce0bd3b6bd02c766bbf6b7e6afb3f026aeac5db6a20792e6a0e5a8069904ec9685bd80f679e3ab867360e8c6722ad0067108e5266ea28f0664b1a33664a2e4d6608c413
  | 8, 5 => 0xb0b62913b01efd54af8e44b8af359018af0a244eadf473f8adcd7c31a99d0106a9536d8da8aceb64a7de7870a70cc526a5c5513da54e664ba451de4ea4072725a3d3d878a3ac4ce7a184c90da05927dd9f574e1a9ee8568d9deb9d439dd97e959d3b975e9cf9c3bc9cee05e09c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19aa7bad89a8d182a9a7af97c9972845b99661cd898a7fe43989ed46797de4ccf97a2ad88979476b8964fc4fc9542aab194ffe11f9452b81d9406f9df93080b4c928a05769244de83923c767591505196913e368f911bcb6190dec3a290943691903af60b8faa1b9f8f0950aa8f0252678ed4acb68e3118c78d842507
  | 8, 6 => 0xe44b50b2e27df1c3deae0fc1dc06615adb747efcd69e5019d4c65289d3ba0645d2b37aa2d277431ed271ba71d0c3bd27d0bc3a17d0ab1f49cff609b7cf7791e2cf54f589cedaf033ce16f6e3ce00b9e2cddc3d11ca5896e9c9123a57c90dcec6c87c4895c82a4e78c6ecb69bc66eb0c5c66c1ee5c634e73dc5af49adc5547d17c3827a75c3753fb4c3101f35c242cba7c169a7a0c11b76cfc09467eac088584ac060a091c02126d4c016ba9bbfb0bb14bfa320febe769f18bd541193bc00f525bbc46b4fba7a062eba53eca2ba2b822db9fc0058b96ac126b9653685b8db3bf4b7f96484b7acf0edb6e02c80b5f481dbb535655eb40dd47bb25ec8e9b110084d
  | 8, 7 => 0xfebb539efdf4a2a0fddc089cfbadfa39fb8cf931f9392866f80adb2cf7e5a0b6f6b22f67f6a010b9f5b49804f3c7c4c5f36e4cfcf27fda76f26d989ff05ab396f029aa86eee8ad45ee18b783ecc677f9ec3c81d0eb7c0bb4eb406b8fea5d0618e9e3dfc4e95ac8b5e8f3ed30e78c552be6527f1ce5685c65e5563db7e47a7377
  | 9, 0 => 0xf9554771c708d5a6c68acfd0c43bc065bc1d1430b03b1c5fa42346308302b3d669904ec96356820c4e31041e44efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa09084020060115210c04000a9080518080099410843020032a030146020010016210c04008aa28421808000021006202000040b1086020021140414c0400a002c42180800d9450843010002a4200c6040020016210c0400240a801181000845008530100090010246020021054008c04000a890031808001a21012301001084a004602000000000000c000c82c42180f65040590540000090200246040065084008c0400420800918080084008123010002a4200c6020060084048c040042280849808008420012301
  | 1 => 0x8280c404000000001840c008c9920918000194214023000003203024600000000a018810002c004091800018850505300000004a0824040000048100804000002c82900001804141230000000a0212402000008404880400000820910200195100063000000042908402000000000001c000002a031008000000000005000320b082600000004002880400c610a01180001884140e3000000042004402000000a048804000000000001000000540620200000a010a40800000400188040000004091020000021412201
  | 2 => 0x240044040062105018c0000000a80110180000521052020000c0702460000000480488040000000000020000005012204000000100c4080000000018404002c004071800010415002300000002a0144020000148404810000012a031008018052505300003008281c6000000148414804000d28846980000001040a204000004280c404000000000000000c211a20180000190588d30000000010244020062105100c000000000000030010503812300000008289040400464c5100c0000c010a091800000042402202
  | 3 => 0x2020a4020000144404810002000c05180000000080a20100000010144040053548414c000082804031800018c414403000031882814600000001501880c00a020a6298000105510c930000000030144040000054028808000002c421010000042440201000002a004402000008410080800c229260980000000540a20100290a018a600000000002840c00c2a12031800019432406300003008280c6000000041210804000028884900800002001220100000001822060000806038c0000ca20a011800000042412201
  | 4 => 0xa21024080046454008c00008aa8062980000004140220100000421004020000105410804000012801100801944140e3000032864804600000010412080400c2a0203180000004140a20200000a020a40200000480488080082a88869800018032412300003284281c6000000048100808008ca886498000000008062020003203014600000000a048810000010a09102001803140630000000a4082408000180a048c000082a08201800018c4141230000328828146000000000000004000000c091020000051081201
  | 5 => 0xa22124040063105008c00000012a03101000d905905300000328a00c6000000140210804000009003100800190588530000000010244040041402028c0000a6280829800000050049204000004020a4020000040048804004c82c6298000000008062010000003024404000010910080800a228064980000001210420100300828146000051544434c0000c610a091800018841504300000000000820c000080e028c0000c6a0a8218000000058842010031842880600000008410080400a4298829800000e02812300
  | 6 => 0x24082402000010821080400002804290080188414023000002a8280c600000000a01880800c622a42980000002040220400310828246000016514018c000000080051010010510006300000002420a402000010541080800a428082980000d90588530000328628046000041016414c0000c418a031800011545006300000008a9084040060144324c00008c8820518000019059053000020a820146000016416324c00000aa08031800000041412202002908298a6000000806028c00008aa8064980001803140a300
  | 7 => 0x4a00c4020000040048808008288005180000004050020400328468046000000048008804000028042901001191041230000000a00924020000084028804002001c05180001193240230000004030246000005514018c0000c018a09180001843241230000000a020a4040000100404810000020a20100801192140e300003004280c6000041402048c00000000001082000000080a20400000428044020000040214804008aa90629800018432402300001320b20a600000008002880400000a8011010011921412300
  | 8 => 0x3188a88260000000480188080000082241010001a510c930000308648806000006416324c00008c992201800000001812201003008a98a6000000094104804002000c091800005800806300000008480c404000008500881000000000108180105100123000000080804408000008510080400c610a03180001883141230000318a4a0a600000080a048c0000000a840902000001540a201000008a00440800000484048080000028031008018032406300003188280c60000001090188040000090209010000010006202
  | 9 => 0x4200c4020000080018804000020a4210080105454063000000040908402000010104881000a020a64980001050180a300000000000c204000000010440c0082a080118000000000401030000c070146000041140414c00008aa886498000184454c93000032862814600001000a048c00002c004051800011921402300000008080c4080052540414c00000000026081800000180a201000002420a4040060085038c000000202421008018423412300000008a108402005054c414c0000c620a82180000000180a204
  | 10 => 0x108202000000042440400000008488200000410402020000000014208000000040441000002888490000000054062000000040824400000004101880000000000908200000000411010000084804400000000020440800000000508100000404122000030282a08600000010942080400002084210080000424842010020a0701460000001090088040000128091020000025041204002326480c6000060115324c0000000140910100105018123000020a2a0046000000115210804000020001102000001204c203
  | 11 => 0xa211a40000000850088000000000828820000052105200000004081c400000014c21480000000800310000000008122000000000024202000010103880000001820310000000510c9200000000020a20200000001044080000182091000000000100104000008a00c4040000144204800000020a64900000003140220000000a018a4000000109018810000019203100000000281220000000000802020000016304800000020a091000000005881200000000000c20800000001004080000208051000000045481200
  | 12 => 0x8688040000001152148000000192091000000000002102000000010a20800000400488000000202051008000020406201000008480c4000000000214404000002c86900000000180a20000000002082040000002028800000000407100000000000a101000002a004400000010d008800000008005100000000004110400000828144000000104018800000029882900000002544120000000070144000000006048800000000082080800004140e200000000010820400001010488040000000090810000003812200
  | 13 => 0x2080c40400000004144080000000408818000045441200000008200c4020000000200404000028082900000000590920000000001022080000081018800000028886900000000008510200000002122040000054048800000022a0310080000454c120000000000902040000140324800000021209102000001040a2000000082a084000000109434800000020a409000000021406200000002001c400000000201880000000002488100000454c5200000000301c4000000000100410000021a051000000000002101
  | 14 => 0x828044080000000010404000011a0310000000515092000000086a0a40000000414108000000000808810000032402200000008080c40400001050188000000000840808000000101101000000b2024000000085100800000028880900000001040220400000408244040000016314800000022a649000000015402204000004a80c40000000c5018800000018a201000000035504200000000001c206000011501880000000002408080000000801040000084880400000010500880000001aa0310000000520c5200
  | 15 => 0x8208040000000162148000000200031020000043412200000008080c400000008d048800000020a629000000045402204000004282440400000c504880000002080110000000150122020000000092208000010402880400001922010000000104122020000086a124000000105100800000010a09100000004240e20000000628144000000000204404000022803100000004241220000000a0a084000000149304800000020a209000000043406200000002082440000000163248000000082051010000052505200
  | 16 => 0x20820000000002344000000000428800000000081100000000001c200000000010040000000000108000000000c5100000000001420000000004244000000000808800000000105100000000000c2000000000304400000000064880000000010d100000000002420000000001044000000000020810000041440202000000501c4000000149434800000028282900000004150120000000428044040000105008808000020801100800005150120000000a498a40000000c1028800000002c20900000004040a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6c1a0641805c0e0581505013048080441003c0e0340c0140b028090240801c060140400c0200400
  | 5, 1 => 0x1e0741c
  | 6, 0 => 0xf43c0883b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a8290a0270982509023088210801f
  | 6, 1 => 0x1545414c52144500f84f1384d1302d12c411282c114490b84811c461143b11043108411003f0f823
  | 6, 2 => 0x1c4701bc261b86d1b06b1a8691a0671985d08c6519063188610b46017c5e1745c16c5a1645815c56
  | 6, 3 => 0x2308b228892205f21c862145921083208812007f1f87d1f07b1e8791e0771d87511c3e1d0651cc72
  | 6, 4 => 0x2742308c9c26c452689926097084962549420893248901b41816824218572449023c7e210522388d
  | 6, 5 => 0x2102d2a4872bcae164ad2b0ab2a82c2a4a829c5f298a5164a4148a3288a1164452809f0d86f2785a
  | 6, 6 => 0x300bf2f876218bd2f0212383915cbb26c4e0d0872e82c2e4392e0b72d8b52d0342ccb20b8b11c8b0
  | 6, 7 => 0x34cd22c881344d033c2733859334cc32cca324c831cc51f84e31851314361d89f2b4c4164c3308c1
  | 6, 8 => 0xe8e138059374590d09937c570f85d3788e3742c370db1a8ba08432368d90d8d835c7e0a8d6354d4
  | 6, 9 => 0x164573bc59060ee208ed3b03008c9f084eb268ea3a4e839c2d3988b0b4300a428164ca394e438ce2
  | 6, 10 => 0x3fcfe3f4682bcfc16476280fb2f4fa158223e4a03e0f73d88e3d4513902d280f4178f33c8323c4f0
  | 6, 11 => 0x1942d290804246d420212888b41c821748b41905410590ec4a1d8591f5031f0d51e05740901400fc
  | 6, 12 => 0x448214446724c592d49b184923e51043ca63f0824389a434bd0c90c28ca108d0b3bc4e08c5f4284e
  | 6, 13 => 0x1642c3ccc74788324cf03a48a0ed1d3fd1c2e11b1151a2f82c231194611745915205141bcfe2ed13
  | 6, 14 => 0x4a0b40a9272906f498ce3b92524c931652448d22484c5420ba128c626cf30b4ad338f01bcb44811f
  | 6, 15 => 0x3a5304bc320288e4b92d3e457148ab114fc4b0fe0d8ba164ca38c804ac271491e36d2a4a4760b480
  | 6, 16 => 0x4ec2b454f61b0594e9114e5082bd3826c234dd004d136321354d10a0b5333d4f209ce4429324c4f2
  | 6, 17 => 0x5082c290bf08ca25050a4c05c284821505722cba151400b8d24fc230ec8b0ec2e4f9042253d4f115
  | 6, 18 => 0x2143b4b949291142c11c2886c46d2e4694851d233a52d450bb5186741c760f86109c6b5154409543
  | 6, 19 => 0x1913052c901d92e4c94a3a4760e5121742b45859128231d9282480a4d03a0b13e25c210ec59268e9
  | 6, 20 => 0x4a0882353c3e0294e3a4590f94d0cc23320d3129330c9351954c
  | 7, 0 => 0x5742c589615800a57d5e55456574e80915c5615b3485656959561575595555153549512682c5407b
  | 7, 1 => 0x57d735c856565715a17015d6f5b87b4dd6d5b16b5696a5a568094595845959c5959965165640f963
  | 7, 2 => 0x2dc56600825fd7d5f97d541545f1555ed7a029795e0564dd775d9752044a5a00a3a55858d745a15f
  | 7, 3 => 0x1646f625581656b6217961d626198559d840900a3a56b5a45160d5b60977554822080a604590d55e
  | 7, 4 => 0x6499164156619540f9115903a209870d42563c2e128260958e460e915d8d631372098b629734003e
  | 7, 5 => 0x66d074019a5c0225598c631945542564d9909555661681280a65d96654826516e091935d80a59d58
  | 7, 6 => 0x5e0240b1a26517f6842d668821150e60da04a11858c210943e5619f679371bd7b67459029895e19c
  | 7, 7 => 0x1644569d1161d5b544d509482699941297856d875c1816357464963695802dc820880a6917859da3
  | 7, 8 => 0x29af180212dc232bd5f6ac476b95b6b5283a1ac6ac59555aa605a964d666a02c6448a66d9c6515b
  | 7, 9 => 0x6e5b81f9b75dd3458c255d1626d970549510b0b73a5b538573569676d1b3129916c9b15c1b02c18c
  | 7, 10 => 0x1a99c5615d7045957d90605687003f6cdbf6f9bd59d7416585669636f1656ece96818f0958d671ba
  | 7, 11 => 0x5615808c45095a6129ac5a153719867146a6e597710593a55f70d8658c256b9c263c822096135482
  | 7, 12 => 0x95cd1a9c216550545551285961859731cb7284a700d5725a66b082575c871c565dd747019b5680a
  | 7, 13 => 0x6c9d41642c61d77601813f9c5029d37495a6297772d816695563dab3a44a0b97d74481569d073dce
  | 7, 14 => 0x5d00a4ddd9658fc1659f5ddd8698e975d85375d65fd7169992159a0029ca640e9029375d189755a6
  | 7, 15 => 0x2083e5e1cb6ad905c00a12881095456ace96344a0f84b0299d2c1814d1a60e9785c4570297d57c23
  | 7, 16 => 0x159dc669d1561c8554fc6819d59ddb6415e0b1d92099656d9b6819a681625dd793f1da0948276955
  | 7, 17 => 0x589b376534209797196866894760455c1e15c1e0641517598d205740e82c77cfe779a25dddd58c59
  | 7, 18 => 0x145b43a581448fe7a4826b9582c9e356dab44dc17a19315880569e7799e50b1d3791902097378de2
  | 7, 19 => 0x585ec095905756258d6009056165b2560596e5877ad700b1706b1563a5ea631e9640263f93748158
  | 7, 20 => 0x62c59099920f958165eb085c258de658ded5603e0b988565e21a9556c9686cd566700a3a56b5e167
  | 7, 21 => 0x66c2c6258861d656f1634dd79085581a95d6482c1657012825208353a5c467859649eb029ee6c96e
  | 7, 22 => 0x5d024655867c056164b05b8566ad5e5553757def7b8e90298d60d850d55a651790b82c0295816555
  | 7, 23 => 0x5e5580298f5e58d7915859d9b26955128e9209815797b62d865e5786196743da65618f1595a3115a
  | 7, 24 => 0x669e3129940b136165587cc5616459089b72c056699775e5f26682458d5f651860b423761ab7c5a1
  | 7, 25 => 0x940a1284a7d0820b40a59d5b6b09a3a425671583f154094826e9b6164590c54168ce90b15a12958
  | 7, 26 => 0x2083e6e5786d04c6dc816b9375e1f120978528565558c7880a5957808df53a55f7d970555557d465
  | 7, 27 => 0x6b882709f83a43e6159d5559a128813a459129865c1580280a7659d63d6302994165ce2080a7dc4a
  | 7, 28 => 0x2873165fc729544ad923a5a6668595e55f7ed74751a6651653a5817e88209563128e93a57458df9
  | 7, 29 => 0x555a6445a078dd45d5ab5d192635de128893a5755a15d6998e72d866ac2c58d8f635a1681ee619f3
  | 7, 30 => 0x681775559c6698f768e95c1d85e5d40b82572c591cc2c72d94089a03a5be0f80a164e90f80a7f563
  | 7, 31 => 0x4dd68555d856d74640e972d867f9cd7c59b56155720565606a6dc0a0b45969859735550282e61937
  | 7, 32 => 0x4dd3a5e0e14446f58ce9618e9615e74dc0a7d55e58de90f911681855542c57d865e1360b45779d94
  | 7, 33 => 0x641181f1775e19a5ddb2208e9668596e845029eb1c0af139636683e7f1ff636007fcaf5d05656118
  | 7, 34 => 0x7ba04129a43a459649895c2037a882809e655c8257a016415f5556178929159633a55d5a0e94dd5b
  | 7, 35 => 0x5a151128e90b059159633f17b6359b5e596699375e5873a5586f0b7555ab58c6a0297e758b45cd92
  | 7, 36 => 0x5559e16579819671645655605735684dc595617967d706f421604e980d5d5cdc6649d65609f028ef
  | 7, 37 => 0x1a9e320973619a03a5e90b1587d84a561556199a165955cd370956861d58555741586a650565a1fc
  | 7, 38 => 0x58dab2099a5a5f168911029f55c5b2605e061c0a6e5e3554560b58c59d6c3a5587ed454d1627c59b
  | 7, 39 => 0x651a63a5787a97f6482c605e665190641ea8215f561110d6076680a4d05962c3e555587fd3459dc2
  | 7, 40 => 0x699d23a594635bc028597598d829943a5c280586825ab4d96863d636ace97ed8b029c63a5556e577
  | 7, 41 => 0x1cd7472c2c128253a4596adb755581800e90f9855a190029fb699546060b3f95f5c057651745a201
  | 7, 42 => 0x5940a545c6164255d0e95e169619a656021029585d15a560e96515e615cd831af56d86129b25555a
  | 7, 43 => 0x55421619ee3a5ab7d9866dd8f128b04d18662977165f66155f63dff6ad8a61974561c9560e95543e
  | 7, 44 => 0x3a5d366c0a75951759870b1961655083603161558240a4d0b00fa015a0e968978269b2165364d918
  | 7, 45 => 0x158028567a5795b9705c0e9555d35e5bc08558445c6561c67b82574586
  | 8, 0 => 0x944566d5a83882852161648209614854598405985213849d4166115548256a10095b70957283e0e
  | 8, 1 => 0x83c5683859864560298c3a61320a13681850957286212579d483a135f459166137aa17166104de13
  | 8, 2 => 0x8708202a138705986c5983d5185d7716482680828640a8684a209728521a5520e7a8598684a83937
  | 8, 3 => 0x85db3166165c95554581164821660f66e1185c0a8780a8621284482094595dc823a5550955b1661d
  | 8, 4 => 0x28598400a16573866135684a8545661581128598482583e1d0940a09611851518621f5cc5986a15
  | 8, 5 => 0x83e178618159e0f841b320a160955a865b483c251661c1661a114563a61c861b385d671161687059
  | 8, 6 => 0x7519b0288285215164255c21f6d0591645987c2587e1102981209778720e0960f094256580a3a613
  | 8, 7 => 0x846138661385d5d20a108688284c59842105561d1644a84d9b8561f8644a851b4164592097084c82
  | 8, 8 => 0x5685987e126320e616145f6138461502a1083c0a86082854821660e12a0e15a0e3a61383c5916425
  | 8, 9 => 0x84c5915a108548202859129708656385e1283c0a85e14165b402a0f87185854e95c218165b3864e9
  | 8, 10 => 0x83e1f6de1887e0f575ea7aa18852121640a02a16765d43a612029f312a1955615838595761784a0f
  | 8, 11 => 0x20a1a85163096138421784e0f84e1302a186061a5de1483c0a844595560f84e0f83c823a59c68059
  | 8, 12 => 0x12a0f02825165631280a209378620f15a1184e1a209be5c0595cc82209638461402a1c84e0e87a13
  | 8, 13 => 0x83a155742587e0f20859556116061f3a5ea875be6de17866170b2110b155028255896783a116de15
  | 8, 14 => 0x166136161387e1a12a1f5560f83e0f87e1a84c0a8540a8661416614864591655502a1f1645985618
  | 9, 0 => 0x128252084a1284a128591284a164821644a2084a1644a1284a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 7 => checkCutEntry dom_54 roots_54 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 292 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 292 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 534 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 534 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 160 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (4918009405020061696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130143__k11_aux

theorem PEqualNP.Outside.V_meta_130143__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4918009405020061696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4918009405020061696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130143__k11_aux.upper, PEqualNP.Outside.V_meta_130143__k11_aux.lower⟩
