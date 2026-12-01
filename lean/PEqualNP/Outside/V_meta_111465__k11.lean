import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111465__k11_aux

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

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xfff0ff00fff0ff00f0000000f0000000fff0ff00fff0ff00f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000f0f0f0f000000000fffffffff0f00000f0f0f0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffaaff00ffaaff00cc000000cc000000ffaaff00ffaaff00cc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfffaff00fffaff00f0000000f0000000fffaff00fffaff00f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffffafa0000f0f0f0f000000000fffffffffafa0000f0f0f0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f00000fcfcf0f000000000fffffffff0f00000fcfcf0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00f0f0f0f0f0000000fffffffffff0ff00f0f0f0f0f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfff0ff00fff0ff00fc000000fc000000fff0ff00fff0ff00fc000000fc000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffaaaa0000cccc000000000000ffffffffaaaa0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffaff00fffaff00fc000000fc000000fffaff00fffaff00fc000000fc000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffafa0000fcfcf0f000000000fffffffffafa0000fcfcf0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffaaff00cccc0000cc000000ffffffffffaaff00cccc0000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffaff00f0f0f0f0f0000000fffffffffffaff00f0f0f0f0f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0ff00fcfcf0f0fc000000fffffffffff0ff00fcfcf0f0fc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffaff00fcfcf0f0fc000000fffffffffffaff00fcfcf0f0fc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_92
def pairsG : List (Nat × Nat) := [(8, 72), (12, 28), (12, 76), (20, 28), (20, 84), (24, 28), (24, 88), (64, 72), (68, 76), (68, 84), (80, 84), (80, 88)]
def r1sG : List Nat := [8, 12, 12, 20, 20, 24, 24, 64, 68, 68, 80, 80]
def r2sG : List Nat := [72, 28, 76, 28, 84, 28, 88, 72, 76, 84, 84, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818671352904]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9f272d81
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x111100000000000011110000808080800000000080808084400440000000000440044020200000000000002020000111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 93 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_92 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_92 == dom_92) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_92 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_92 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_92 roots_92 goal_92 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_92 goal_92 := by
    have h0 : isConstB dom_92 goal_92 = false := by decide +kernel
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

end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 5 := S_92.noCircuit

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 36), (20, 52), (20, 84), (32, 36), (32, 96), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [4, 20, 20, 32, 32, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [36, 52, 84, 36, 96, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [52863805186084, 74973290177632]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c66307f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd6672ffd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (17, 81), (18, 26), (19, 27), (19, 83), (24, 26), (24, 88), (25, 27), (25, 89), (64, 72), (65, 73), (65, 81), (66, 74), (67, 75), (67, 83), (80, 81), (80, 88), (82, 83), (82, 90)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 17, 18, 19, 19, 24, 24, 25, 25, 64, 65, 65, 66, 67, 67, 80, 80, 82, 82]
def r2sG : List Nat := [72, 73, 26, 74, 27, 75, 81, 26, 27, 83, 26, 88, 27, 89, 72, 73, 81, 74, 75, 83, 81, 88, 83, 90]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73714847783496, 20939094968346, 73749069711441]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (20, 84), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 72), (65, 73), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85), (80, 81), (80, 84), (80, 88)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 17, 20, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 68, 69, 69, 80, 80, 80]
def r2sG : List Nat := [72, 73, 28, 76, 29, 77, 81, 28, 84, 29, 85, 28, 88, 29, 89, 72, 73, 81, 76, 84, 77, 85, 81, 84, 88]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [75922494528584, 27579332708380, 75973896456273, 88051549281364, 23146741712924, 74818684539208]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x658dddcd
  | 5, 0 => 0xd90b74ad93d72c428275208479ab10215d05abd81e233b2e1bae26e4
  | 6, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cf33300000000000033330000c0c0000000000000c0c0000222222220000000022222222cc00cc0000000000cc00cc0323200000000000032320000c0c0c0c000000000c0c0c0c333333330000000000000000
  | 0, 1 => 0x33330000000000003333cc88cc8800000000cc88cc8830303030000000003030303c8c8c8c800000000c8c8c8c800000000000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x314c056b3105634a05639105863145614705635405
  | 6, 0, 0 => 0x631405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc3e0701ff00000f00336672003c1f8019f00780f79ff8000
  | 0, 1 => 0x3f803f19bf3ff0fe10c7ecffc007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7502a07a9ff51505f287366728afd5fba9bf51785f79ffd56b
  | 0, 1 => 0x15802bbbff7fd0f410dfedffc002a94
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcda8750d
  | 5, 0 => 0xdcc6ccf1cc23a9d28883396c3711957c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 7 := S_93.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 80, 81)] (by decide +kernel) (by decide +kernel) low_116

namespace S_118
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 50), (34, 98), (48, 50), (48, 52), (48, 112), (64, 96), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (80, 84), (80, 112), (82, 86), (82, 114)]
def r1sG : List Nat := [4, 6, 18, 20, 20, 22, 22, 32, 32, 34, 34, 34, 48, 48, 48, 64, 66, 68, 68, 70, 70, 80, 80, 82, 82]
def r2sG : List Nat := [36, 38, 50, 52, 84, 54, 86, 36, 96, 38, 50, 98, 50, 52, 112, 96, 98, 84, 100, 86, 102, 84, 112, 86, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [37479265886244, 37479064544306, 37684417671776, 52863838859812, 37685424304676, 90255019484244]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1c8095e
  | 5, 0 => 0x8bc3d1d632aac7820acab954083fb1d3
  | 6, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00ab54000001540000015400000154000220022002200220022002200220022000055000000550000005500000055aa00aa0000000000aa00aa0000000150000001500000015000000150000280028002800280028002800280028550055005500550000000000000000
  | 0, 1 => 0x2a802a80000000002a802ad40054005400540054005400540054
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x615905368105736155315405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffff81c1f3321ccc1f8f83003fc060001f03c00f7ff8000
  | 0, 1 => 0x3ff00ff9f0e7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b57fa9d1f3323ccc158b83aaffd7ea8d1f17c45f7ffc950
  | 0, 1 => 0x15400a1bf3eff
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
  | 5, 0 => 0xdd8d97a0d7cad21bc9e1a4f7a2c26e8c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 7 := S_118.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 36), (8, 72), (12, 28), (12, 44), (12, 76), (20, 28), (20, 52), (20, 84), (24, 28), (24, 88), (32, 36), (32, 96), (40, 44), (40, 104), (48, 52), (48, 112), (56, 60), (56, 120), (64, 72), (64, 96), (68, 76), (68, 84), (68, 100), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [4, 8, 12, 12, 12, 20, 20, 20, 24, 24, 32, 32, 40, 40, 48, 48, 56, 56, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [36, 72, 28, 44, 76, 28, 52, 84, 28, 88, 36, 96, 44, 104, 52, 112, 60, 120, 72, 96, 76, 84, 100, 84, 88, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [74818671352904, 75008656564260, 75007514911840, 88047773819988]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb29681249bd2476b965ff8fb883076ed
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080000080800000808000008080000000044440000444400004444000044462222222222222220000000000000000000000000000000111111111111111188888888000000008888888800000004444000044440000444400004444000220022002200220022002200220022010101010101010101010101010101010
  | 0, 1 => 0x1010101010101010101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x321855310755310655432105
  | 6, 0, 0 => 0x321055
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3807c3c1fff0000003ffff00ff00383c3e000ccc787000fd
  | 0, 1 => 0x38fff02
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x28507905c3c1bffaaa4801556d92ff127a3c3e445cccf8f155fd
  | 0, 1 => 0x30eaa02
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf23f3c66dfb8d4cb966cf63a6946ba640db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_94 : List (Nat × Nat) := [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_94 : Lower dom_94 roots_94 goal_94 7 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

def isoMv_115 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91

theorem low_95 : Lower dom_95 roots_95 goal_95 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 80, 81)] (by decide +kernel) (by decide +kernel) low_94

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 72), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (32, 36), (32, 96), (33, 37), (33, 97), (40, 44), (40, 104), (41, 45), (41, 105), (48, 52), (48, 112), (49, 53), (49, 113), (56, 60), (56, 120), (57, 61), (57, 121), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [4, 5, 8, 9, 12, 12, 12, 13, 13, 13, 17, 20, 20, 20, 21, 21, 21, 24, 24, 25, 25, 32, 32, 33, 33, 40, 40, 41, 41, 48, 48, 49, 49, 56, 56, 57, 57, 64, 64, 65, 65, 65, 68, 68, 68, 69, 69, 69, 80, 80, 80, 80]
def r2sG : List Nat := [36, 37, 72, 73, 28, 44, 76, 29, 45, 77, 81, 28, 52, 84, 29, 53, 85, 28, 88, 29, 89, 36, 96, 37, 97, 44, 104, 45, 105, 52, 112, 53, 113, 60, 120, 61, 121, 72, 96, 73, 81, 97, 76, 84, 100, 77, 85, 101, 81, 84, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [23146741910556, 76111338284128, 76111473089608, 14539812003876, 76111335409745, 23335905019932, 75922494528584, 76111473091680]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 7
  | 6 => 31
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd4c4422f14e5ae7d9aa6de5c4cebd8688d70308155473c5117d923e
  | 6, 0 => 0xff39a440f23c4207ed57d10dd87c20aed7ca5fdad0bfe6c2c917278ec600064cbdc46414b67eac129d952cbd9b8a75cc85f13fbb80892a8a731587a75b719aa5530e53734faa9a7c45881f9e3b42634e345f24ad3312b03129cb4fe7252af566251607301818d50e101876130a89ffb008930b1b05e6eda104fbbe0f
  | 7, 0 => 0xf36265a2f0619e8fd61221bdcdd223a0bdf27411bcf88b7eab927ca7a916c3b2a3933c6a9b78a8688b63455073bf584e66f7d17c62c57de84962669d3d78b30f2b929a8120e0c8c4
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c8c8c8c8c800000000000000001013333010133330101333301013333cccccccccccccccc00000000000000000000000000000003333333333333333cccccccc00000000cccccccc000000033003300330033003300330033003300c8c80000c8c80000c8c80000c8c800030303030303030303030303030303030
  | 0, 1 => 0xcc88cc88cc88cc88cc88cc88cc88cc8a2223333222233332222333322223333c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb332000033320000333200003332000000cc00cc00cc00cc00cc00cc00cc00cc3030303030303030303030303030303cccc0000cccc0000cccc0000cccc00033333333333333333030303030303030
  | 0, 2 => 0xc8c88888c8c88888c8c88888c8c8888b3333030333330303333303033333030c0c00000c0c00000c0c00000c0c000022222222222222222222222222222222c0c0c0c0c0c0c0c000000000000000000003333000033330000333300003333c8c8c8c8c8c8c8c8888888888888888a2222222222222223333333333333333
  | 0, 3 => 0xcccccc00cccccc00cccccc00cccccc033303330333033303330333033303330cccccccccccccccccccc0000cccc00033330000333300000000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccb3330000333300003300000033000000cccc0000cccc0000c0c00000c0c000001010101010101010101010101010101
  | 0, 4 => 0x33333333333333333300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x330200550c100b154308128550c2048154324220750c200615440c20405
  | 6, 0, 0 => 0x10324250a60c908060560c234048560c909700560c950a2c560d609550560cf0804856003081005510324234060c908851360c200e48560c90804456403242005610324f08060c908038560c93402c56
  | 6, 0, 1 => 0xc908014764040c908060c908d28560c908d20560dd08051c60c93c228560c96c200560c2680505610308051260c908100560c050b48560c201950560c250a48560c2341005610324050b6
  | 7, 0, 0 => 0x308051215837c908050570c908050a15c40c908050570040c9080518324220050570d624201415c3242014153700324050b15800c909428560c978201415c324201448570c908050571c00c908d00560c908055415c00c93c20056
  | 7, 0, 1 => 0xc980201415c37490805057
  | 8, 0, 0 => 0xc90805056
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff8000000000fffe67fe603fffffe0000000000001fffffffff0001fffe000000001e1e1e03fc000198019fc000fc000001fbf3
  | 0, 1 => 0xe39f9f9fc7fe0fff99ff9c7ff0ff999999fffb0001f801ffc00fffe1e1e1fc03f03fffffe040cf001fe01ffc00fffe00001fbf3
  | 0, 2 => 0xe3999999ff8affc1fe01ffff3000000001f8000e3999999c78a0fc00000000000ffe01fe003ff0ff999999c78a0e39fffffffff
  | 0, 3 => 0xf001ffe1ffffc0fc1e1e1ffbfffffffe01ffc00f0000000000000ff9f9f9ffffff001e001e0000f00000001f800f006666660004
  | 0, 4 => 0xffffe1e1e03fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff9111112648cb6e45fe4036fffff55555264c0000aaaaad9b38925fffe09123424be1e1e4bfc3491ba01bfc902fc0aaaabfbf3
  | 0, 1 => 0x5e7bf9f9fcffe1f7f99ff9c7ef3ff9bbbbbfffb7491fa01ffc90bdb41e1e1b403d03f55554040cf491fe01ffc90fffffffffffff
  | 0, 2 => 0x3eb9bb99bff9affd1feabffff32480aa00bf8901e3999999c78a2fc00000122400b6e01fe0036f3ff999999e7ca1e39bbbbbdfbb
  | 0, 3 => 0xf6dbffe1ffffc6fcbebebffbffffffff55ffedcf4915401524007ffbfbfbffffff491f401f6c90f491fe01ffc90c006444440004
  | 0, 4 => 0xfffff5f5f6ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 57
  | 7 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb1d61ffa4b63374b3880509a3403b55729cb4fe7
  | 6, 0 => 0xfa0dd59ef21c4119e863d3c4e6ec9396e4c72270e269e89ce04a872dddfd7883dc29082ccf75c9dbcc8fa5d9ca9b78eac3e03a50c3c59946bf61ce7abdce412cbbf9d0d5ba477d5ab5cae217b598b56ba62a542aa455e3d39ed4e4ef9e19cc89959baac08562927683381569827459017df7bdbe746d3b22742122b76fe3aeeb6fc6b7e66f40ec786e8678806c33cb6a5e11e71a5cb5f61d5ae2ed60534bc4a04c2db3c247b1187f44bcb20b4406d36a3ab3b60934ca3c1f3178ef1d2f95c9772b192e3423d79c13230fc9072253daa82034d4b71a3d0cf50c33af110b3484ef06a8ad42
  | 7, 0 => 0xfe062aa8f64b362cf476c5d5f2c48082f0d71c25d2953b03d19c27b9ce189fc0cccb0285c3e03a5090b8d5e99041d7e28bf79fb68b1f343287b8ef6b82fe92577f48a6dc7330ab097225d74b68cbee9b5d899d495c5491135588ceb150560ced459f7b623979f2f7328aca9e3012a4f71a9e14f319fc30e913fcf8380fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3840000000000000000c001210000104400000a100002044000006101000184000000002000484040002101000284040000001d41048000080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x12110
  | 6, 0 => 0xfd772eb8439dac9bb35a669987625423
  | 6, 1 => 0x8266f4fc506b222a8cc274dfa
  | 7, 0 => 0x2e22ee2e62622e2e2eeee2e2622e26e2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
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
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (8, 72), (10, 26), (10, 74), (12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (18, 26), (18, 50), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 26), (24, 28), (24, 88), (32, 36), (32, 96), (34, 38), (34, 50), (34, 98), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 52), (48, 112), (56, 58), (56, 60), (56, 120), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 6, 8, 10, 10, 12, 12, 12, 14, 14, 14, 18, 18, 20, 20, 20, 22, 22, 22, 24, 24, 24, 32, 32, 34, 34, 34, 40, 40, 42, 42, 42, 48, 48, 48, 56, 56, 56, 64, 64, 66, 66, 68, 68, 68, 70, 70, 70, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [36, 38, 72, 26, 74, 28, 44, 76, 30, 46, 78, 26, 50, 28, 52, 84, 30, 54, 86, 26, 28, 88, 36, 96, 38, 50, 98, 44, 104, 46, 58, 106, 50, 52, 112, 58, 60, 120, 72, 96, 74, 98, 76, 84, 100, 78, 86, 102, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77026318096968, 46240999158308, 61633487053852, 24250565281818, 77206706723400, 77060539828308, 77146442179680]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 4
  | 6 => 24
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe52b1c8fba1efe1c7b310ea9644f1e89
  | 6, 0 => 0xfdfd1678f8bc6304f76ec4ddf61df846f3f8209eeb7dfa62cf097fc5c5920f95a419e321919ac70b818f51a67e25c1557829dace7541fa406c59f8685fe7c8065a484c8b302ec8e2233de51b20b6c2f51e7f40b41b5ec6e9144533d2089e3321
  | 7, 0 => 0xffa47019ef1d8f74ce630649c9dcc0d1c4b9451ab75da4bb9eb586be7d93125063fab46e4900c2cb45cf79b54121a499407e183817d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000a8a80000a8a8000004055554040555540405555404055556aaaaaaaaaaaaaaa800000000000000000000000000000005555555555555555aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402a2a00002a2a00002a2a00002a2a000050505050505050505050505050505050
  | 0, 1 => 0xaaaa0000aaaa0000000000000000000111115555111155551111555511115556aaaaaaaaaaaaaaaa22222222222222200005555000055550000555500005555aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a955540001555400015554000155540002aaa80002aaa8000222200002222000005050505050505050505050505050505
  | 0, 2 => 0x222222222222222351511111515111115151111151511112aaaa8282aaaa8282aaaa8282aaaa82850500000505000005050000050500000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a951515151515151511111111111111112aaaaaaaaaaaaaaaaaaa80002aaa800044444444444444444444444444444444
  | 0, 3 => 0xaaaa8888aaaa8888888888888888888804040404040404040404040404040406aaaaaaaaaaaaaaaa82828282828282850505050505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x188282a8c47015462018aa4188205
  | 6, 0, 0 => 0x18a086158629818561a84101586a1580561d4548158835080d61a8534158629840561a84091580310405520c408318711020f61a8407158620358561a84b01586a101256
  | 6, 0, 1 => 0x20d428218620398561a840d9586a1350561a840d1588350a6061a85986186a102e56
  | 7, 0, 0 => 0x6a102082b80620418561a840a40ae01a850415883508102b806a14c0561a840815ee3508102e1c71508102b80835081061d542040ae01a84069586a1020c2b8d42c82057
  | 8, 0, 0 => 0x6a102056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0000001fe0007fffffff807ffffff00000000000003fffffffff0000ffff00000000038f83807fce00000001fe0000fc000007e7e3
  | 0, 1 => 0xfc0000000000038ffc0ffc71fffffff039c1c7c680ffc0ffc007ffffff039c1fffeff003f003ff800fc0000001c6003f03fffff8181c
  | 0, 2 => 0xfc63e383978e300e707ff1afff0fc00ffff8c000000007e000e3fc039c1fffef8ff00e7071f1afffffc00ffe0038e300e7071f1a
  | 0, 3 => 0xff8c039c1c7c68700ff18f80004ffff00001f9f8c0fc0000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd20fd08ffe4a06b7e4bde006d7ffff92529212500001b6b5b7b6b924affff09490d22578f8392ffce5206d087fe4a09fc122957e7e3
  | 0, 1 => 0xfd2090009200038f7c9ffcf1fdfffffb7debe7e780b7c0bdc006d7fffffffffffffff483f423ff928fd20b508be6423603edd6a8181c
  | 0, 2 => 0x48214181879eb1be71fff3afff0fdadffffac948120017e120e7fc6fbd7fffef9ff09e70f9f9affffff5afff6f38e309e70f1f1a
  | 0, 3 => 0xffacb79cbe7c68600e410a00004ffffdaf7df9fdc9fc0000048480
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
  | 5 => 4
  | 6 => 30
  | 7 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9315c9a98815ee69302ec8e216508b8c
  | 6, 0 => 0xf14685fae630d416d53f521ecb6de26daffe837badb1ba19abe7c392a408a560a0e7e8529d7f6765995690ca9908ca208870eb7667d0031b6554d6105204903b4704b4fb427ffe9d33afad742f2285752cc3c1982743674321c3e6581c041e2e1a44a58216718ec014e06d240f44ca420b71a2b90794ed70
  | 7, 0 => 0xfb022fcedd5a9d66d37497c9ce5d6c26caad8994be7047f6afb03a38a95904f9a6db65159f0900429ea5623e9629d1cc91edaff88ed503768a8e202877c76deb743552236cc792ab6b3ea211635d6ed160b05f565f44859744996c483b20f4e134e3af23313480692faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200000000000a10000018400001210200104400001110200008404000e10200048400001110000018408000000100104408000a101000484075041202002004065041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10820
  | 6, 0 => 0x22b82de4731cd0b1631a946324e8398a631483
  | 7, 0 => 0x918d234a318c65234a5194626318d2318d1898c6
  | 7, 1 => 0x11
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 39), (8, 72), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (17, 81), (18, 26), (18, 50), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 26), (24, 28), (24, 88), (25, 27), (25, 29), (25, 89), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 50), (34, 98), (35, 39), (35, 51), (35, 99), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 17, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 80, 82, 82, 82, 82]
def r2sG : List Nat := [36, 37, 38, 39, 72, 73, 26, 74, 27, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 81, 26, 50, 27, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 26, 28, 88, 27, 29, 89, 36, 96, 37, 97, 38, 50, 98, 39, 51, 99, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 52, 112, 51, 53, 113, 58, 60, 120, 59, 61, 121, 72, 96, 73, 81, 97, 74, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 81, 84, 88, 112, 83, 86, 90, 114]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [25354388457500, 38583072481316, 14539188214300, 76111506774600, 77026331152712, 78250265551968, 90259463873620, 62772328274460, 90341538613530, 47378037613618, 78164363200593, 77147583832100, 90259699344468, 78250265551953, 47378980742194, 73714915089480, 78310392219729, 78310861850705, 21076601228314, 90340733295688, 90345028265058, 61633503896860, 14539845677604, 78164832968785, 90405157804616, 90258994111571, 75922528213576, 90259695880276, 78164834535505]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 98
  | 7 => 520
  | 8 => 308
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xffe1572ef0e9e890e02a7145daa3ae91b1de1815a08f6bee7ac6f4534012930f3d20a70e3b641325
  | 6, 0 => 0xb6fb9453b441c041b179aa52aee79c03ac23a20fa971b5c9a8540746a06dd2f79f38c0069de683ac9bc2a3a093b76209932055d5930adb1290d7394f8cf978fa8ce1506d85fd088683a23af981d00eaf7fb0ce2d7f7d08657ebea1f47e193baf79f301e278c0624175fb8f057424d5467379465c6f7b8ee46e943d31681c2bd8641a96f06371d0255ddce08f5c5acbbe5c1869cf5b8c226b54ffcb0f54b5594552a242154f587d254afe4458482d4baf46f2ebeb46c4e32c3d9eee823c36bc953b2c79263701c37135f4bfaf34b86c72336e17be32661e5a2eb0086b2afd9d0727093f3427084eda23577f391588c0ca09db4f4309b85706073ca05003bf5544
  | 6, 1 => 0xff43a6ecfec2bd39fd061afcfc7cdb1bf879bf90f650e6d8f5d78a13f56af151f567f3d3f47bda82f2bf4699f009bd03ef422d6be785ba67e4086f5bdad734a0daa878b5d9f164cfd7ddda9cd532b932d40e2480d12d4ba0d090d974d041f235cad52075ca70b54bc8fd9935c3691120c18963cac13bbf51beefa5efba243dc3b91e08c7b8ab4a52
  | 7, 0 => 0x2155d0df20917237205d165a1ffdbfd21bfface31beb56421bd8fca61b0541cd1ad3174419a027c118f07d3e185335d218494a11183f5c7417f82e6017dcf0d8175e0d31174d791116e980191626d59d15fac8e8157da31b15434d6313a5ece61355f3c8133f340b132f3bae13207f3a12ffe99e12e538361280c4e811925abc1160b519115cf0b7113ef71310cd78f01066cc86101ff8e10f22631f0e150fb00d6560e50d44cb490d1c85c60b125a9b0ae8e4030a6e63b809e815d909cf7e1108faad3108a2edba0842130f07950f8f06a58873067e8d7005b0d54a05566afd05356f3f04c9b6e704892bf4032ae2240217f6ea01cb1711012c01f600a61875
  | 7, 1 => 0x3d3fb4213c9a4dfb3c09677a3bc6ce883b05962c3af7f12a3ab1f08239f0b0df390b0574390150a33642a91835fecd0834b92a0c347988ef33f4f10c33486476332fb37b3315346132bdc41632bcf50632988ce5328181fc32661e5a321f683331fd01b231f3002231d1d33131b13d9530e757482f3496002ee83a8a2e62bb862e5863012e5488252da28bf22d13142b2cc663a72c9534402bebff812b51879f2adb17f5296d42432904cf2528a315c1289969d02877ab412831dca628115a8227e2bb652757f5d6265d765726354cc325fe02b42540486c253ce80a2525f79c251ff9a023daaaca23c86183237b0ade231151c222ed42222264a4d9221de1df
  | 7, 2 => 0x613d779f60840b226069481f604625b95f57bf115ecd45525ec343c25dc02c935c7a3f085c703d785bb92f6e5b6771f65b29e6e45b128f205a68c5775a11f8265a0cd13059b6305d593190ac5843081a572a366256522feb562cec54559320a9556ef3b3546efe655452cfc0539ee27653197ccd52f40680513f5bdf50767cff506c7b6f4e53b6504dfdcfab4d7ce0cc4cc8e0974c37c6724bc468224b5f680a4ab1fe8f4a3d53c2498c6bec496638ed48f312d648471d16472c79c24575c7ca44ff4dfa44c5664a44a32a5d44825fff44422726442856a0436df6ca436afadc434e2aa442e8938c428bfec1412de94d40d2088b407630863e232a3c3dbcd721
  | 7, 3 => 0x828287ca82649a208164c5b6814e4b0480e6c360802f8b5e7fdbfd9b7f570ff07f1142b37e476e5d7dd0fff87c71808a7c0960437a9ae258798c0a6d7902e98c78c4b46f78bfda4378b5d8b3770b5dba75ef86537533679174cdec9b7438f9e273a8c54e7318b350729d4aaf728b6a4472723b47723ce1a7718535487151c986713c407e70ec57cc70bbaed67062918c6f799e876e93a4626e6c0d696e3cf1986dd47e7a6d995c446cb71cf26c27a52b6bf1dd566b7f01cc6b31f0d06b0090816a0ff7c169be3a496931d89668fadfa067bcf1776732415f671cd93c66e948406622f0a964271bc16403b65762fa3f2962f03d9962d50a1d6204a61d61e77217
  | 7, 4 => 0xa00af08b9fe28b5d9f3874cc9f1ea91d9e176ecb9e0b91d79e0341399d46d0fb9d12b76f9bd8e9f99b7673659b731ae09b56ddee9b11dea199ce928c997d5677984822e4981a16b397976eaa97274a2c97202e2096ec295d96e295d2967d22f8946084ed93ed1cdc92f334499248a4349216380591bbdcff919a16929127c9dc91238f3e90a02dff909417778f5a87fa8f20acde8ebddac68e6e89888cee458f8c7551018c0fcc978bbaf12b8b00c48f8ad8f92289c688a088f805f588c14bb888a91eb68876fd14883da61f8801cbff87ef607b87e2d2c0876d61b8875bae1685965489859514ce858fcc768547db88849c6bf684028cb283ad5b25833ce7a0
  | 7, 5 => 0xbd858808bc7cbc86bc5c52a1bc464da1bbf5bfafbbc3745ab94cd0e8b908c761b895ebd7b87874a3b86a9f2fb82cf026b8177a8cb7d46b43b7ca69b3b77241e9b6fad843b6c19e31b53e23dab4c80584b43da558b3dd09e5b37eeb31b2bd564eb21e64d6b20b34aab1ea9f0eb11aa062b086d258b0125224b001a025ae8de99eaddfb1cdadc02be2ad3ce00bace65a85acc2a15dac6bf723ac5bd2c7aa4681d0aa346c78a99ad198a92d13a9a8d2cb49a89b58dba7a959eca764f077a6b7216ca6b712faa5e6dd05a5702216a4ed4832a3f43a8ba3e62296a3b46c57a2feb719a2ccd645a2b3e0a9a1e98882a1d567b1a1808c45a169b9cba090027ba037214b
  | 7, 6 => 0xd9c529f5d9b69e25d8e3238cd82d9777d76397dbd6dfe4e7d43ee6d4d39c51fed3462c4fd2ba8ec5d295f810d27dc9bcd275bea4d2514c02d240b5b8d2306997d1142c07d0a2f2ecd045cd86cf007eb0cee5fbffce50cfe5ce3ec4abce303a49cd667a45cd363cf4ccdefedaccccd2a2ccc78e7ccbfdc99bcb5fd5d2cb287269cb1388dccaf61bb6cad384d9ca483f32c9c5cd65c96a27d9c95440f8c945605bc90df1b9c8e3deddc8807e8fc7183897c624f8b2c5d810bac59130ddc5687563c537b917c5186684c4fbddbbc345d83ac3171db2c2c5603ac2c02331c2b50eb4c2a30e25c17e92afc14fe3edbffa0792bf6b2baebde9c8c3bdd298e1bd8f8998
  | 7, 7 => 0xfb914d86fb6e9cfdfa6d2ca9fa53ca16f9f3480af9867827f90298b2f87004ccf743ed7bf6f942c0f49dd205f3cdfd05f3a93316f32e15a5f2f19ae5f2d20cf5f2af6122f264f621f1b5788ff0fd0ca1efeb3a30efd50b66efd19e52eefe3d26edc8dd90edb1d2a7ed4a3ecaeced6a9bebfa5a3aeb4bb17aeae07d5be9f30323e984d8d0e96b3a0fe8174263e7ce666ee7838ffee6503b9ae5d3c32de5abbc3ae56bc6ade4607d3ae4205b86e3a3d84fe364c988e2aa69b2e21b8cede0e9f8b1e0951d45e02fe6a6e0268d43df3923bedf0681a5de9e41e1de50faa1dde397fcdd447cf9dd17d239dc752f1cdc40dd8fdc36dbffdbbbd8b2db2e107dda0e7596
  | 7, 8 => 0xff2c0fadff0e9892fed7e13afd9c6aa0fd7f85defd3676a8fcaae203fc2a0446
  | 8, 0 => 0x382406ff379bce513758d8c1360b263135fd664934a6bbf3348ca9593380ffa7332bc412326090e231fa58a8316233783158e5f730720d462fed1c872eeb9d9e2e33970b2de250752d9095e52d5db3a82d194d4a2d137bb42be090c12b61d0852a68cb132a23fcd82a134ad9299e18fb24582c8422643afd20d53b2f20d44a151fdcceb81ca7503e1c92f1f71b5611741b3c369e1aa6076c1a69146e1a5449f419cec221191da05117beeb92179e92531783eafc17583170166078f415ecdf7b14f6021314eae91713e03d4013525e141312c72d10cf47f70fb213a20fa664460f6354fd0f59536d0ea2ab780e5087eb0a4c400801d56b8a0163536b0061b503
  | 8, 1 => 0x64f44a9f64d3b50362a144556256236e6176ff935fe8db155f23f9495f09e6af5ed814615e46c38d5e39d9dc5e2929975e10b92b5d220a4f5c2d37a15bd6234d5bbbe13e5b104e755abc8ed059e3bf545968daf458afec955790b90a56bc14ea569d824c5624840a5320374052ffcd5b52f4ce404fd860234fd261444ef8d9b44d6518eb4d2c78994c976bcf4b9cd3284b8cf7014a80849f48812873485d335648262bfc4747e7a8454ab35b44832c8744542e9c438943f44201285241ee016441bedf3841579f7d4129e34b411db98440bb73743fb6052e3fa2db913f5b16513f3c68383ea9d6383e70b65839a231d339575b6338b598033878e26b3842a06a
  | 8, 2 => 0x9cf57c319c702a6a9c5450049c0fc3bf9aa275e79a1ae87b98dd79eb9749932f973ed5bb971b78fa9570bdbb93ef512a925af4c59073265d9016997d8fb8059a8f137f868e9eb3de8dd25d7f8cf5db518c5352438bd5dd3d8a4cadd08a4c21108a31c075890870db879fc4ff873abcfc87229b2986f6d09986dc950e84800e6c846c584a84554d618379858d82b4986e8028538a7ee6df907e29734e7dbe67387caee35a7b71e4607b6994847b4f81ea781bbe8877d5462577a9b5ef7656ba3b75ae762f7432ac4a73d6544573c806ee734612e371d18b37712eded3702538916be59fe46ba5f3e66ba28d86698745fb6921447666a00faf668c0c9265a3f96a
  | 8, 3 => 0xd33a43c5d303e22ad2ef3c3dd2e7ae7fd157a9bfd0a58c92cfa4cb5dcf7e006acb56f0a8cb510693caa8a944ca30b375ca247a61c749d4ecc4c3a943c44606acc3b68ee5c39c7c4bc28f7a3bc25b793ec2054b3fc1c7c6d9c1162fb5c068b8e9c01f313fc010bcfdbfa849dfbdfb7090bcfa3e40bceb6dddbcb47917bc25a7b5bc234ea6bbe3c326ba7e2584b990bcdcb8a6039ab816bc4ab7f3667ab7304f88b6e81122b63c66bbb5582d9eb31cb028b2eae545b2de2e72b1b9b89cb12b8a76af93f7f8aea6f46ead8cfad3aba938e9aba72f48a9167427a693bdeea3d2fef5a35d48d6a2dc573ea2856c09a22ad984a1227608a01ea3699fdffdca9d5b548d
  | 8, 4 => 0xff350b83fe1aa226fd833675fc53be82fbb7c077fba678c4faea3f8cf9eda84ff88aecd1f7e6fda7f7705476f5fca222f5d284e5f2d80fa1f20aecb0f10c4031efd70c9eeee682d4ee4e9137ee43f5cfec06ed34eb96dffce86b9dcae7ab06f8e7a23e5ee7629ee4e548998ee5439b84e4ee52bee4326305e3db6be9e267e2dcdfdddd12dfae7212df7e4a35df333469deea97d0ded08536dde64920dd5b6bc8dd2e048add2d8388dc3c4b8bdb9cc1d4dacbd15ada117184d92f797bd8bf007fd7575791d5d65817d4289873d422d79e
  | 9, 0 => 0xf4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9b777c4cfb34acaf8b0f7c4aeac905a35aa83b7faa4f402a5904481bd867a87587be7163e6c79d2d16992b6f74d8b8bdc36c21e2330be63352a92cbe4227957f7158a5a4a120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff00ffffffffff00ff00ffff0000ffff00000000000000000000ffffffffffff0000ffffffff00000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffcfc0000fcfc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfafa0000fafa0000fafa0000fafa0000ffff0000ffaa0000ffff0000ffaa0000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffffff0000000000000000fffffffffafafafaffffffff00000000ffff0000ffff0000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xffff0000ffff0000fcfc0000fcfc0000fafafafafafafafa0000000000000000ffffffffff00ff00ffffffffff000000ffff0000ffff0000cccc0000cccc0000fafafafafafafafafafafafa00000000ffffffffffffffffffffffff00000000fffffffffffafffaf0f0f0f0f0f0f0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0
  | 0, 3 => 0xffffffffffaaffaacccccccccc88cc88fffffffffffffffffcfcfcfcfcfcfcfcffff0000ffff0000ffff0000ff000000ffffffffff00ff000000000000000000ffff0000ff000000ffff0000ff000000fafafffffafafffff0f0f0f0f0f0f0f0ffffffffffffffffcccccccccccccccc0000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xffffffffff00ff00ffff0000ff000000ffff0000ffff00000000ffff0000fffffcfcfcfcfc00fc00fcfcfcfcfc00fc00fffffffffafa0000fffffffffafa0000fffff0f0fffff0f0fffff0f0fffff0f0fffffffffff0fff0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0000ffffffffffff0000
  | 0, 5 => 0xfafafafafafafafafafafafafafafafaffffffffff00ff00fcfcfcfcfc00fc00ffffffff05050505ffffffff0505050500000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffff000000000000000000fefefefefefefefeccccccccccccccccffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 6 => 0xffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f000000000000000000000ffff0000ffff0303ffff0303ffff00ff00ff00ff00ff00ff00ff00ff00ffffff0000fffa0000ffff0000fffa00000505050505050505ffffffffffffffffffffffffffaaffaa0000000000000000fffffffffffafffa0000000000000000
  | 0, 7 => 0xfffffffffafa0000ffffffff00000000fafafafafafa0000fafafafafafa00000000000000000000ffffffffffffffffffffffff00000000fcfcfcfc00000000fafa0000fafa0000ffff0000ffff0000f0f00f0ff0f00f0ff0f00f0ff0f00f0ffcfc0000fcfc0000fcfc0000fcfc0000fffffffffafafafa0000000000000000
  | 0, 8 => 0xfffaff00fffaff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffafffafffafffa0000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffff0000ffff00000000000000ff00ff0000000000ff00ff
  | 0, 9 => 0xfcfcccccfcfcccccfcfcccccfcfccccc05050505050505050505050505050505f0f00000f0f00000f0f00000f0f00000fcfcfcfcfcfc0000fcfcfcfcfcfc00000000ffff0000ffffffff0000ffff0000ffffffffffff0000ffffffffff00000000000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 10 => 0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00fffffafafffffafafffffafafffffafaffffffffffffccccccccccccccccccccaaaaffffaaaaffffaaaaffffaaaaffffccccffffccccffffccccffffccccffffaaaa0000aaaa0000ffff0000ffff0000ffffffffffccffccccccccccccccccccfafafffffafafffffafafffffafaffff
  | 0, 11 => 0xfffffffffafafafafffffffffafafafafcfcfcfcfcfcfcfc000000000000000003030303030303030303030303030303f0f0fffff0f0fffff0f0f0f0f0f0f0f000000000000000003333333333333333f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fafafafafafafafaeaeaeaeaeaeaeaeaffffffffffffff00ffffffffffffff00
  | 0, 12 => 0x3030303030303033333333333333333ffffffffffffff00ffff0000ffff00000000ffff0000ffff3333ffff3333ffffaaaaaaaaaaaaaaaaffffffffffffffff05050505050505050000000000000000ffffffffffff00000000000000000000fafaaaaafafaaaaa0000000000000000fffffcfcfffffcfcfcfcfcfcfcfcfcfc
  | 0, 13 => 0x50005000500050005000500050005f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffff0303ffff0303ffff0303ffff0303fffffcfcfcfcfcfcfcfcfcfc0000fcfc0000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 0, 14 => 0xfffffcfcfffffcfcfffffcfcfffffcfcfcfcfcfcfcfcfcfcccccccccccccccccffffccccffffccccccccccccccccccccffffffffffffffffffffccccffffccccfafafafafafafafaffffffffffffffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffff00ffffff00ff00ff00ff00ff00cfcfcfcfcfcfcfcfcccccccccccccccc
  | 0, 15 => 0xfffafffafffafffafffafffafffafffaffaaffffffaaffffffaaffffffaaffff00000000000000003333000033330000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcfafa0000fafa00000000000000000000fffff0f0fffff0f0ccccc0c0ccccc0c0fafa0000fafa0000aaaa0000aaaa0000
  | 1, 0 => 0xcccccfcfcccccfcfcccccfcfcccccfcffffffffffffafffafffffffffffafffafafaaaaafafaaaaafafaaaaafafaaaaa0000000000000000fcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaaaffaaffaaffaafffafafafafafafafafafa0000fafa0000aaaaffffaaaaffff00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 1, 1 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffffffff00ff00cccccccccc00cc00fcfc0000fcfc0000cccc0000cccc0000ffffffffaaaaaaaaffffffffffffffffccccffffccccffffccccccccccccccccffffffffffffffffffffffffffff0000ffff0000fafa0000ffff0000fafa0000ccccccccccffccffccccccccccffccff
  | 1, 2 => 0xccccccffccccccffccccccffccccccffffffffffffaaffaaaaaaaaaaaaaaaaaaffffff00ffffff00cccccc00cccccc00fafafafafafafafac8c8c8c8c8c8c8c8fafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaafafafafafafafafaaaaaaaaaaaaaaaaaccccfcfcccccfcfcccccfcfcccccfcfc
  | 1, 3 => 0x303030303030303ffffff00ffffff00000000000000000005050000050500000505000005050000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000f0f00000f0f00000f0f00000f0fffffccccffffccccfcfcccccfcfcccccaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 4 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffffcfcfffffcfcccccccccccccccccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffffffff0000ffff0000ffcc0000ffcc0000ffffffffffffffffff00ff00ff00ff0000003333000033333333333333333333
  | 1, 5 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffffffffff0303030303030303f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff05050505050505055555555555555555aaaaaaaaaaaaaaaafafafafafafafafaffff0000ffff0000ff000000ff000000
  | 1, 6 => 0xfcfcfffffcfcfffffcfcfffffcfcffff03030000030300000303000003030000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffffffffffffffccccffffccccffffaaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055fffffffffffffffffcfcccccfcfcccccffffff00ffffff00ffffff00ffffff00
  | 1, 7 => 0xffffffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffa0000fffa0000fffa0000fffa0000ffffffccffffffccccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff03033333030333330303333303033333ffffffffffffffffffff0000ff000000fffaff00fffaff00fffaff00fffaff00
  | 1, 8 => 0xff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffff05ff05ff05ff05ff05ff05ff05ff05000000000000ffff000000000000fffffffafffafffafffaff00ff00ff00ff00fafafa00fafafa00fafafa00fafafa0005055555050555550505555505055555
  | 1, 9 => 0x505ffff0505ffff0505ffff0505ffffffffffffffffffffffffffffff00ff0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffffffffffffffffffff00000000050505050000000005050505
  | 1, 10 => 0xfffffffffff0fff0fffffffffff0fff0ffffffff00000000ffffffffffffffffff00ffffff00ffffff00ffffff00fffffff0fff0fff0fff0fff0fff0fff0fff0fffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000fffffffffffffffffafafafafafafafa
  | 1, 11 => 0xffff0000ffff0000ffff0000000000000f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffccffccffccffccff00ff00ff00ff00ffffffffffffffffffff0000ffff0000f0f00000f0f00000fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 12 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ffffffffff0000ffffffffffff0000fffffffffff0fffffff0fffffff0fffffff0fffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f0000
  | 1, 13 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f00000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x70d14000c5000403170916500150114000c500070a13090850007120a11085000403100f0c500070e0d080c500070b0a0908507040201000660504030201006
  | 6, 0, 0 => 0x7240a01080c6000403010800266040a2501000c1c724120a0301080c700042303210f0c60004031701000c60007120a220800600040a0321091660020070e01080c60007040a011f0c600040a031e0916600041d0108001c607041b0f01080c70004031a08180c600070a0d19000c600070d0800180c6
  | 6, 0, 1 => 0x40a03102f0c60032040a03090860007120a010831600040a030108306040a03022f010c700040a031a080c60028040317010c600040a03130908600040a2e01000c600072d0a01080c600040a03082c1660004172b01000c600041b0108002a600040a03092916628040a0302010c7000427010800066
  | 6, 0, 2 => 0x403390f010c60004170100340c600040a0309083860004370317010c60004031709003660007041701000c60004030100350c6000403172f090c60004030d14000c620070a01080c16700040a0908341660004330301080c6000403172f010c60007040a09081660004030f01140c607040a0201000c7
  | 6, 0, 3 => 0x42303392f0c60042070a0d080c6001541010800066000a0d0800400c60020070114000c60007040a010830600040a0311080c6003f0a0301080c6003d150a010800600070a3e01080c6003d0403170100600033c1701000c600043b0301080c600070a1301080c607120a0f01080c70004033a08000c6
  | 6, 0, 4 => 0x4460114000c60020270108000c600040a03091916600040a03080045600040309081816600040a0309084460004430114000c60020073901000c604410a030908167200b0a0301080c7000a3c2b01000c60007043301080c6003d070a0d08006000b040a03090860007120a2f0908607050a2101000c7
  | 6, 0, 5 => 0x74a1d0108000c7003d043b030108600070b0a01080c600070a4c01000c600044b0301080060007040a11080c6074a0a0108000c707043901000c0670504033901000c7000403020100066000a0309084916600150a0119000c60015010800180c60004031700480c600040a4701080c600040a03011f0c6
  | 6, 0, 6 => 0x3170100490c6000403104d000c6
  | 7, 0, 0 => 0x7040a3721010c7002007230108000c700040a035701000c7000704080048180c7000456030f01080c700040a030155000c7003d040a030108547000301530018490c7003d040a5203010870004032f0119180c70007040a0151000c700040a2f0908340c700280441030108067000403500108180c70004034f0100180c7003d040a0301084e7
  | 7, 0, 1 => 0xa0301005d490c70007040a0f01080c700040a035c08000c7000704011900180c7000a0301005b490c700040a035a01000c700040a030159190c7000408004834180c700040a370319480c700040a031e00480c700040a031301080c70007040a1900480c712040a030f01080c80020070a2101000c7000437030848180c70058041b0108000c7
  | 7, 0, 2 => 0x301085418490c7000401190034180c7003d040a03212f017000423033901000c70007040a2501000c700040a0301080c61700040a031701000c70028040a0301140c700040a036001000c7005f040a0108340c700120a030108001c7000437030119180c70004031e0100180c700040a210100400c700040a031e01005e700040a190048340c7
  | 7, 0, 3 => 0x7040a0108002a7000441032f0108067000704660108000c700032f010818490c700040a030100650c70064040a0321010c70032040a0301080c700040a030201000c700040a032f090816700040a0301080c637003d040a032f09087000441030108006270007120a090108007004207040a21010c700040a033e01080c700040a0f0108340c7
  | 7, 0, 4 => 0x7040a01080c167003d040a031900487006e040a036d08007002004030114000c7006c040a0301080c7003d040a37032101700040a0301006b0c700040a032208000c700643d040a0308487003d040308004818700040a036a01000c7000a032f0119490c7000403690800680c7003d07040a21010070000040a03090816600040a030100670c7
  | 7, 0, 5 => 0x643d040a0301197003703010818490c7003d040a030f01087003d0403011900187000a08004834490c700070441010800067003d42040a030108700040a2b0119000c700643d04030108187003d040a210100347003d5f040a030108700040a030100720c7000a37030848490c700040a377101080c700040a030170000c700040a0301086f0c7
  | 7, 0, 6 => 0x12040a032f090870004410108003406700040a035300480c705040a032101000c8000403017600180c7000108003418490c7000004031701000c600040a032f01140c70028040a0301750c70028040a0339010c7000a37030119490c7000a031e0100490c7000474030114000c700733d040a03010870004413703010806700040a0108340c167
  | 7, 0, 7 => 0x2804032101180c700040a7f0309080c700040a0301080c38700040a7e0301080c700040a0301007d0c700040a03017c000c7000423034d19000c7003d040a037b010070007120a2101000c7003d040a030d0800700040a0301080c7a7000a01190034490c700040a030179000c707040a2101000c06800040a030108780c7000477033901000c7
  | 7, 0, 8 => 0x86040a0301080c700040a030854480c700040a011400340c7002004033901000c700040a038509080c7003d040a030108167003d28040a0108347003d040a03840100700040a030108830c70020070a2f01080c7003d0a0308004849700040a038201080c700040a0301080c81700040a370301140c70007040a0114000c700040a030800800c7
  | 7, 0, 9 => 0x40a03392f010c700040a03018d000c700040a030119540c7008c3d040a03010870004031e1701000c7000403018b00180c7003d0a0301190049700040a2f0108400c7008a070a0108000c700040a890301080c700643d0a03010849700040a030188000c700040a0301194e0c7003d030108001849700040a030187000c700040301084e180c7
  | 7, 0, 10 => 0x40a039301080c700040a370108400c7003d04920a0301087003d040a030108917000a03015300490c7000403019000180c704410a032f09080c80000070a0d08000c600040a0301088f0c7000403211701000c700040a0301080c31700040a035001080c7000403210154180c700040a03018e000c70020070a3701080c700040a032f01750c7
  | 7, 0, 11 => 0x40a032f09190c7002042070a01080c7006407040a01080c70007120a0108001c70004030908001836700040a370301750c700040a370339010c70004032f0908180c70007040a0175000c70007040a3901000c7000403212f01180c7003d07040a2f0108700200a010800400c7002804030153180c7003d040a03011400700040a030119940c7
  | 7, 0, 12 => 0x437032101180c7003d07040a3701087000a03010854490c70042040a0108400c7000704210100180c700040a270108000c70028040a03015d0c70064040a0108340c70028040a03015b0c7000a0301084e490c700040a030108960c700040a017500340c700040a390100340c700040a0309190036700040a030195000c7003d040a2f0108347
  | 7, 0, 13 => 0x40a030108990c7000403015354180c7004204030108180c700040a034c01000c74a040a030108000c800040a030108980c700040a030197000c7000421010034180c7005f04030108180c70020070a0d08000c700040a030f08480c7000403190048180c700040a0e0301080c700041d030108000c7003d20070a01080070042040a0308480c7
  | 7, 0, 14 => 0x40a0301009f0c7003d040a030175007003d040a033901007000441030108009e700040a030f01190c700040a0301089d0c700040a0301199c0c70042040a0301190c7003d040a0108004070004034d08009b0c700040a039a01000c7000b040a0301080c70004030f0108180c70007040a2208000c70007120a2f01080c7005f040a0301190c7
  | 7, 0, 15 => 0x28040a0848340c700a504a403010800704410a0301080c16800040a030d19000c700a304030108180c70004a2030119000c70007120a3701080c700040aa10108001c70007040a7f01080c7003d040a0321004870004030d0800180c7000a032f0908490c700040a030100a00c700040a1e2b01000c70004032f0153180c7003d4207040a01087
  | 7, 1, 0 => 0x40a0301080c44700040a032fa7080c7002804010834180c7000441030f01080c700044103080048067000437030153180c70028040a031e010c7000308004818490c700040a032f015d0c70028050a0301080c7000704015300180c700643d040a032101700040a032f015b0c7003d040321010018700040a0301a6000c700040a0308480c167
  | 7, 1, 1 => 0xa030f0108490c70007040a01005b0c7000301190018490c7006c3d040a0301087004207120a01080c7003d040a03a90108707040aa80108000c8000a21010034490c700040a0301190c167000401530034180c70028040a0119340c700044103017500067000a03190048490c700120a010800400c70004030108180c167000a37032101490c7
  | 7, 1, 2 => 0x3d28040a030848700040a01005d340c7000704010854180c707040a030f01080c800040a01005b340c7003d040a46010800700040a030100ad0c70007040a0188000c7003d040a03ac0800700040a3703015d0c700040a3703015b0c700040a03ab08000c7008607040a01080c700040a030108aa0c70007040a01005d0c700044103011900067
  | 7, 1, 3 => 0x7040a018e000c700040a0321014e0c7000403011400180c700040a03b101000c7000401085434180c700040a03018b000c7003d28040301081870004b01b0108000c7000403010891180c700040a520301080c70004030108af180c707040a1d0108000c8003d040a7f030108700040a031eae000c7003d07120a010800700040a031400480c7
  | 7, 1, 4 => 0x4b50a0301080c700040a031e2f010c700040301b400180c700040a032101540c70004030108b3180c700040a030108b20c70007040a2f01190c7003d040a03850108700040a03019c5b0c7003d0a0321010049700040a0309084e0c7003d0403015300187003d28040a03011970007040a01080c31700040a030119910c70007042f0108180c7
  | 7, 1, 5 => 0x3d040a0301005d707040ab90108000c800201b030108000c70028040a0301530c700040ab80301080c707040a2101000c1c8004103010800490670020070a0800480c700040a2f0119340c7000403b70100180c7000441460108000670007040a3708480c700040a030100b60c7000a030108490c1670004033901000c06700042f010834180c7
  | 7, 1, 6 => 0x40a030100ba0c7003d040a032f084870024040a0301080c7000441030114000c700040a37031e010c7003d04030108541870020070a0119000c700040a080048400c700040a031e09003670007040a3701190c70007040a1e01000c70007040a0108960c700040a031e2f090c70007050a0108000c7002007010800180c7000704370108180c7
  | 7, 1, 7 => 0x403390100180c7003d04032f0108187003d040a034f0100700040a0301bc000c700040a011900400c70064040a0308480c700040abb0108000c70007040a0e01080c70007041d0108000c7000401080018400c700040a1e0100340c700040a03212f090c7004207040a08480c700040a037500480c700040a033900480c700040a030151000c7
  | 7, 1, 8 => 0x40a030108be0c7003d040a3703084870064040a0301190c700040a031001000c7000403210048180c7003d07040a080048700040a030153540c700040abd0301080c700040a03090108167006404030108180c7004207040a01190c7003d040a032f011970004035c0800180c7000a03011400490c7004207040108180c7000403017500180c7
  | 7, 1, 9 => 0x423030f01080c700040a03c101080c7003d0437030108187005f040a0309080c700643d07040a01087002d040a0301080c700040a032f01290c7003d040a08004834700040a030108c00c700040a032501000c7003d070401080018700070a010800bf0c7000a031e3c01000c70073040a0301080c7002007410108000c7000a2f010834490c7
  | 7, 1, 10 => 0x40a030048720c700040a037000480c700643d040a0108347003d040108003418700040a030f09080c7003d040a37030119700040ac40301080c7003d040a031e0100707040a1b2f01080c800070a010800c30c700040a03210f010c700040ac20301080c7000403014d14000c7003d07040a011900700040a032f01530c70042040a0321010c7
  | 7, 1, 11 => 0x40a0308002c36700040a370301530c70007120a0800480c700040a032f082c0c70007040a0153000c7003d040a032f6d08700040a030108002a700c90441030108007000466030108000c700a3040a0301080c700040a030108c80c7003d040a01190034700040a010800c70c700c6040a0301080c700040a0301c5000c700040a430119000c7
  | 7, 1, 12 => 0x28040a0319480c700640a030108490c700047f030108180c700040a460119000c700040a0301cb000c7000712010800180c700040a030108ca0c700040a015300340c7000403170901000c7002804030848180c70015410a0108000c7000a03017500490c7000a03390100490c7000446010800180c7003d0a032f010849700040a038401000c7
  | 7, 1, 13 => 0x3d0a370301084970007040a0108540c700044103210100067000403850108180c7000321010018490c7002804030119180c7000403010800cd06700040a030108cc0c700040a0309080c1670007040a01084e0c7008c040a0301080c700040a7f0301190c700040a0321010c1670028040a2101340c70007120a0119000c7000403530048180c7
  | 7, 1, 14 => 0x40301005d180c7003d0423034d0800700040301005b180c70007040a0108b20c700040a010854340c70004920a0301080c700040a018800400c70004030108180c817003d040a030176007003d0a0108003449700040a030108af0c720ce070a0108000c800040a03005b480c700040a038501190c700040a01084e340c700047e030108180c7
  | 7, 1, 15 => 0x4032f0848180c700040a03b701000c7000a46010800490c70020071b0108000c700040a03d0010816700040a030908910c700ce040a0108001c7003d28040a032101700040a0301b4000c70004230a03212f0c700040a030108cf0c7000704b50a01080c7003d040a0301530070004b0033901000c7000403085448180c720040a0301080c168
  | 7, 2, 0 => 0x40a0301290c16700040a032f19480c7000a7f030108490c7000403010800d2d17000403170119000c704410a032f01190c80007040a2f09080c7000403011954180c7
  | 8, 0, 0 => 0x40ad3032101000c80000040a032100480c7003d12040a030108008000064040a0301080c70004410a032101000c800040a03010800cd0c800040a031e0901000c800004207040a01080c70000040a030175000c70000040a033901000c700040a030119005b0c800003d040a032f010870000040a010800400c7000020070a0108000c70028040a0301080c068000007040a3701080c7
  | 8, 0, 1 => 0x40a032f01080c06800003d040a37030108700040ad4030908000c800040a03015300180c800040a030119000c36800000403210100180c700230a03010800490c800003d07040a010800700040369010800180c800040a03010800d20c8000403010800180c36800040a030108000c6280028040a030108180c800040a03210901000c800040aa1032f01080c8003d040a03010800488
  | 8, 0, 2 => 0x40a370301080c06800d6040a030108000c80020040a030119000c800040a03010854180c800040a03094d08000c8002804410a0301080c80007040a0108000c06800a53d040a03010800800040a7f032f01080c80005040a030108000c800200403010800180c80004d503010800180c80020040a030800480c80007040aa10108000c8006e040a030108000c800003d040a010800347
  | 8, 0, 3 => 0x28040a0301190c700040a030108009b0c800040a030108002c0c8003d040a03016d0800800040a032f0108180c800002804030108180c70028040ad40301080c8003d040aa40301080080004b00a032101000c800040a010800340c0680000040a7f0301080c700040a03213901000c80028040a030901080c8000007120a0108000c700040a031e0119000c8000028040a0308480c7
  | 8, 0, 4 => 0x40a0301d908000c800040a03a80108000c800040a03010800bf0c800d8040a370301080c800d7040a030108000c800643d040a0301080c800200441030108000c80007040a032101000c800040a1b030108000c8003d040aa1030108008003d0403010800180c80000040a038501080c700000a03210100490c7003d040a030800480c800000403015300180c70004740a030119000c8
  | 8, 0, 5 => 0x40a032f08480c7002804b00a0301080c800040301080018680c800040adb030119000c80004410a032f01080c800000403010854180c700040a01080034180c800da040a030108000c8003d040a0301080006800040a03010800c30c800d8040a010800340c80000040a0301005d0c700040a37030108180c80000040a0301005b0c70007040a010800180c8003d040a030119000c8
  | 8, 0, 6 => 0x40a370308480c7003dd8040a03010800800040301080048180c80004410a370301080c8000007040a0800480c700120403010800180c8000704410a0108000c800040a030108000c1c80000040a032f01190c70004230a032101000c8000004032f0108180c70000040a034f01000c70012040a030800480c800dc040a030108000c800040a032f0901080c800ce040a030108000c8
  | 8, 0, 7 => 0x40a370301190c70000040a031e01000c7000007040a0119000c700040a09010800340c800000437030108180c70000040a080048340c700000704010800180c70007040ad40108000c800040a71030108000c8003d040a0301080018800040a03011900480c800040a37030901080c80004410a010800340c8003d0a03010800490c80012040a030119000c80007040a090108000c8
  | 8, 0, 8 => 0x3d040a03080048700040a030908000c368003d04410a03010800800040a03080048e00c80004770a032101000c800000a032f0108490c700040adf030108000c8002804230a0301080c80004230a034d08000c80004b00a032f01080c800040a03690108000c800040a030800480cde80000040a011900340c700040a03010800dd0c800040a032101005d0c800000401080034180c7
  | 8, 0, 9 => 0x40a030176000c700000a01080034490c70004a103010800180c800200423030108000c800000a37030108490c700003d040a03011900700040a0301e108000c800040aa1030800480c80000643d040a030108700040ad5030108000c800003d0403010800187003d040ad4030108008003d040a030901080080007040a032f01080c8000704b00a0108000c800040a030108000c9e8
  | 8, 0, 10 => 0x28040a0321010c70004230a032f01080c800d707040a0108000c8000403010800180c0680007040a1b0108000c8003d040a03014d080080000040a030153000c700040a030175000c068006e3d040a03010800800000423034d08000c70020070a030108000c800040a030800480c06800040a03d02f01080c800040aa1030119000c800040a031e2101000c80020040a032101000c8
  | 8, 0, 11 => 0x4230a370301080c8000403010800180cd180000040a030108540c700ce07040a0108000c8000704230a0108000c800003d0a03010800497003d040a032101000c80000040a0301084e0c700d63d040a0301080080058040a030108000c8004207040a0301080c8003d04b00a0301080080012040a0309010800800040a030119000c06800040a03010800400c800040a032f01084e0c8
  | 8, 0, 12 => 0x40a032f09080c700e5040a030119000c80000040a03212f010c700040a03010800e40c8000a03010800490c06800e30403010800180c800040a03011900180c80007040a0108000c1c800d8040a030119000c80004e20a030108000c8000441030108000c068000aa103010800490c80004230a010800340c8003d07040a03010800800d80403010800180c800040a03080048180c8
  | 8, 0, 13 => 0x4410a030119000c80000040a370321010c700000403080048180c7000007040a2101000c700044103010800180c8005f040a032f01080c80004e60a030108000c800040a03090800480c8003d04230a0301080080007120a030108000c804410a03090108000c90012040a032101000c80004410a030800480c8003d28040a0301080c800da3d040a0301080080000040a03090800367
  | 8, 0, 14 => 0x403011900180c700040ad4030119000c8000042040a0301080c70004410a0301080006800a5040a030108000c8000a0301080018490c800040a030108000cde800040a03090119000c80004d403010800180c80000040a210100340c700005f040a0301080c70000040a031900480c70020040a032f01080c800040309010800180c800040a032f0f01080c800040a03011914000c8
  | 8, 0, 15 => 0x40a032f01080c1680004b00a030800480c8003d040a0301080036800c9040a030108000c8003d040a032f01080c8000403014d0800180c80000040a030d08000c70020040a010800340c800040a03010800e00c80020040a370301080c800040ae7030108000c80004560a032f01080c800040aa4030108000c8000403010800d2180c8008a040a030108000c80000040a030f01080c7
  | 8, 1, 0 => 0x301080018490c7000ad403010800490c800040aa1032101000c8003d07040a0108000c800040a032101000c5e80007040a010800400c80004b00a030119000c8000a0309010800490c80000040a0301080c167000028040a0108340c700000a03080048490c70004b003010800180c800410a03010800490c800003d040a0321010070004410a460108000c800040a03014d19000c8
  | 8, 1, 1 => 0x40a030119ae000c80012040a032f01080c80007040a030119000c80020040a030d08000c800040a03a70108000c800040a032101000c06800040a030108000ce98003d20040a03010800800070403010800180c8005807040a0108000c8003d040a010800340c800000a03011900490c700e8040a032101000c8003d040a370301080c800000441030108000670007040a030800480c8
  | 8, 1, 2 => 0x42303010800180c80004ec0a030108000c800e3040a030108000c80012040a370301080c80000040a2f0108340c70028040aa10301080c800b00a03010800490c80004230a030800480c80004eb0a030108000c800ea040a030108000c8000007040a2f01080c70000040a030114000c700003d28040a03010870000040a030108910c70004b041030108000c800040a030108000cd18
  | 8, 1, 3 => 0x4230a030119000c80012040a010800340c800040a03210100180c800d8040a030908000c8
  | 9, 0, 0 => 0x3d040a030108000c80028040a0301080c720040a030108000c800040a032101000c7040a030108000c36804230a030108000c807040a030108000c8000a03010800490c704b00a030108000c8040a03014d08000c800040a030119000c7000403010800180c7040ad4030108000c8040a03090108000c800040a030800480c704410a030108000c8
  | 9, 0, 1 => 0x40a03010800180c8d8040a030108000c8040a030108000c068040aa1030108000c8003d040a03010800700040a010800340c700040a370301080c70007040a0108000c7040a03010800480c812040a030108000c800040a032f01080c7
  | 10, 0, 0 => 0x40a030108000c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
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
  | 0, 0 => 0x3fffffffff00003ffff0ff0000000000000000000000000ff000003fffffffc0000000000000000003fffffffc0000000000000000003f03ff003f00003ffff0fffffffc000000000ffff80000000fff000000000000fff03ffc0f00e38e738e38ce338e38e78e32a
  | 0, 1 => 0x38e0000038fffe40000000000003ffc00003fe38e40000000000000000000000fff0000000fffffffc000000000000000000000fffe73fffffffc00000000000ff000003ffc00003fffffc00000fffffffc000000000fff03ffc0ff0fc0f80003f0fc00fc0fbf03cc
  | 0, 2 => 0xff000000000000000ffff80000000fffe70000000000000000000000000003fffffffff0000000000ff000000000000000fc0f80000000fffe738e38ce3000000000000fffffffffffffffc0000000000000fffe70000000000fff03ffc0ffffff000000000000ffffbffc0f
  | 0, 3 => 0xe38e70003f0fc00e00e3f03c8fffffffc003f0fc00ffffbfffcfff000003ffc00003f000000000000000000000000000000000000000000003ffc00003f000000000000fffffc000000000fff03ffc0ffffffffc003f0fc00fc0fbf03cc00fffffc003ffffc000003fffff
  | 0, 4 => 0x3ffc00003f0000000000ff000000003ffffc000003fffff00000000003f0fc0000003fffc000000003ffffffff8fffe400000fffff003ffc00003ffffffffc0f00fff000000000000fff03ffc0ff0ffff80003f0fc00ffffbfffcfff000003fffffffffffffc00000
  | 0, 5 => 0xfffe738e38ce338fffe7fff2f00000000003f0fc0000003fffc0ff00018ffffffffc700018000d000000003fffffffff000fc003f000000000003f0000000003fffc0ff0000000000000000000000000f0fffff0003f0fc00fc0fbf03cc00e38e73ffffffff8e38e78e32a
  | 0, 6 => 0xe38e73fe3ffe33fe38e7ffffa00fff000000000000000000000000fffffffffffffff00007ffffffffffffc0fc00ffc0ffffc0000f00000003ffc00003ffffe400000ff00018ffffffffffffffffffff00e38e70000000000000000000000fffe700000000000000000000
  | 0, 7 => 0x3fffffffc00000000000000000038e38ce338fffe40000000000003fffffffffffffffffff00000000003f0fc00000000000000000003ffc00003fffffc0000000000ffc003ffffc0fff00003f0f0000000000000000ffff80000000fffe700000000000000000000
  | 0, 8 => 0x3f03ff003f00003ffff000000003f0000003f000000000000fff003fffffffff000fc003f000fffe70000000000000000000000000003f03f0003f00003f03c000e38e73fffffffffe38e7ffffaffffffffffc00003fffffc00000fffffffc000000000ffffc0000f
  | 0, 9 => 0xf0fc0f80003f0fc00ffffbf03ccff00018c71c731cc700018000d000000000000000000fff0000000f0000000003f0fc00ffff80000000ffffffffc00003fffffc00000ff000003fffffffff0000000000fffffffc00000003fffffffffffff000ffffffffffff000fc003f0
  | 0, 10 => 0xf0000000003f00000ffffbfffc0fffffe73fff8ce33fffffffff2ffffc0f80003f0fc00fc0fbf03cc00ffffff8e3fffff8e38e7ffffff0fffffc003ffffc0fc0fbfffff00000003ffc00003fffffc00000f0fc0f80003f0fc00fc0fbf03cc00ffffff8e3fffff8fffe7fffff
  | 0, 11 => 0xfffe73ffffffff8fffe7fff2ff0ffff8000000000000000000000f00007fffc0f03ff000040003000fffffc000000000fff03ffc0f00000003ffc0f03ff03f040fc3300fff003ffc0f03fffff07ffc3f00fffe738e38ce338ff8e7fe32eff000003ffffffffffffffffff0
  | 0, 12 => 0xf00007fffc0f03ff03f040fc33ff000003ffc00003fffffc0000000fffffffffffffff03f07fffff00e38e73fffffffffffffffffffff00018c0000000000000000000ff000000000000000000000000000e38e700000000000000000000ffffff80003f0fc00ffffbfffcf
  | 0, 13 => 0xff00018c01c001cc0000180000000fff003fffffffffffffffffff00000000000000000fff03ffc0f00e38e73fffffffffffffffffff0ffffffffffffffff00007ffffff0ffff80000000000ffff80000000fffffc003ffffc0fff03fffff00fff00000000000000003ffc0f
  | 0, 14 => 0xffffff83ffff0fc3fffffffffcff0ffff80003f0fc00fc0fbf03ccfffc0f80003f0fc00fc0fbf03ccffffffffffff0fc3fffffff03cc00fffe73fffffffffffffffffffff000ffc003f0fc00000f8003c0ff000003f03ff003f00003ffff0fffc0ffc003f0fc00fc0fbf03cc
  | 0, 15 => 0xfffe73fe3ffe33ffffe7fffff00fffffffe3ffffffe38e7fffff00000003ffc00003f03f0400000f0fc0f80003ffffc0fc0fbffffff0fc0f80003f0fc00ffffbfffcf000000000000000000000000000fffff000000000000fc0fbf000c000000038e0000038e38e400000
  | 1, 0 => 0xf0fc0ffc003ffffc0fc0fbf03fc00fffe73ffffffffffffe7fffff00e38e738e38ce338fffe78e32a00000000003f0fc00ffffbfffcf00e38e738ff8cfff8fffff8e32f00fffe738e0000038fffe40000000fffffc0000000000000000000ff000003fffffffff000fc00000
  | 1, 1 => 0xe38fff8e3fffff8e38e78e3fa00000000003f0fc0000003f03c0f0000000000000000fc0f80000000e38e73ffffffffffffffffffff0fffffc003f0fc00fc0fbf03ccfffffffffffffffffffffc0000000000003ffc000038fffe400000fffffffc003f0fc00ffffff03cf
  | 1, 2 => 0xf0fffffc003f0ffc0fc0fbf03cf00e38e738e38ce338e38e78e32aff000000003f00000fc0fbf03c000fffe7000380e000fc0e3f030c00fffe738038c003800003fff2000e38e73fff8ce33ffffff8e32a00fffe738e38ce338e38e78e32af0ffff80003f0fc00fc0fbfffcf
  | 1, 3 => 0x3ffc0f03ff0000400030ff0000000000000000000000000ff00000071c000007000180000000e38e73fff8fe3ffe3fe78ff3b00000ffc003ffffc000000003f0fffc0f80003f0fc00ffffbf03cc00ffffff8e38cfff8e38e78e32f00e38e738e3fffff8e38e7fffff
  | 1, 4 => 0xfffff000000000000fff03ffc0fffffff80003f0fc00fc0fbf03ccff000003fffffffffffffffffff00000003ffc00003fffffc0000000ffffffffffffff8e38e7fffffff000003f0000003ffc0f800000fffffffff03ff003f00003ffff00003f07fffc0f03ff03f040fc33
  | 1, 5 => 0xffffff8e38ce338e38e78e32a00fff000000000000fc003f000cffffffffffc0f03ff000040003000000000000000000fff03ffc0f00fffffc000000000fff03fffffff00018c71c731cc71c71871cd500e38e738e38ce338fffe7fff2fff000003f0000003f0000000000
  | 1, 6 => 0xf0fffffc003ffffc0ffffbfffff0f000003ffc00003f000040000000e38e73fff8ce33fe38e78e32afffffffc003ffffc0fc0fbfffff00fffe738e38ce338e38e7fff2fff1c718c0000000001c71800005fffffffc003f0fc00ffffbf03ccff000003fffff003ffffffffff0
  | 1, 7 => 0x3fffffffffff00ffffff8e38ce338e38e7fffff00000003fe000003ffffe400000fffc0f80003f0fc00fc0fbf03cc00000003f03ffffff00003fffff0f03f07fffc0f03ff000040fc33ffffffffffc00003f000000000000000003fe3ff003ffffe7ffff0
  | 1, 8 => 0xfffffffc0fc000000ffffc0000000ffffffffffffffffffffffffff0fffffc003f0fc00fc0fbfffffff00018ff1fff1cff0001bffff000fffffc00000000000003fffff00fffe73f03ff003f00003ffff0000000038e38c0038fffe7fff20ff1c718c71c731cc70001871cd5
  | 1, 9 => 0xfffffffc71fffffc70001bffffffffffffffffffffff00003ffff000000000003ffffc000003fffff00e38e73fffffffffe38ff8e3faff000000003f0fc00fc0f80000000e38e738e38ce33fffffffffff00fffffffffffffffffffffffffff00018c00000000700018000d0
  | 1, 10 => 0xfff003ffffffffffff03fffff00000003fffffffffffffffffff00fffffff03ffffff00003fffff00fff003f03ff003ffff03ffffff0ffff83f03fffc3fffffbffffffffffffc003ffffc000003fffff00fffffc0000000000000000000ffffffff8e38ce338fffe7fff2f
  | 1, 11 => 0xff000003ffc0000000000000000ff000ffc000000000000000000000fffffc00000ffc0000000000ffffffffffffffffc0fff03ffc0ffffffffff03fffc3ffc0fbffffc00000003fffffffffffffffffffff000000000000000fff000000000fff003fffffffc0fff03ffc0f
  | 1, 12 => 0xfffffffff03ff003ffff03fffffffffffffffc00003ffffffffc0ffffffffffffffffc0fc0fbf03cc000000000fc00ffc0ffffc0000f00fffffffffffffc000003ffffffffff003fffff003ffffffffffffffffffc000000000fff0000000ff000003ffc00003f000fc00000
  | 1, 13 => 0xfffff003ffc00003fffffc00000fffffffffffff003ffffffffff0fffff003ffffffffffffffffc0ffffff0000000000000000000000f0ffff83fffffffc0ffffbfffcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb6dbdffffffffff6db7bfffffff4924224900000249248400000ffdb6d6bfffffffe4db6d52480f8892494bfffffffc0492512480f44249297f03ff003f2492bffff0fffffffffff6adabfffffedb7f022fff001248952552fff03ffc0f11e38e738e38ce338e38e78e32a
  | 0, 1 => 0x33492423ae900403afffe492500dd410423ffd20483fefbfc9254022db6001248952552fff01b6c0ffffffffe4924a92a492486492b0bbffff7bfffffffe0db6d76da2fff492423ffd20483fffffc92540ffffffff6dadfb7f6fff87ffebff0fc0f80927f0fc09fc0fbf03cc
  | 0, 2 => 0xff492423ffd20483fffffc9254033fffe720820882209248649220ccb6dbdffffffffff6db7bfffffff492422db520482dfe4fc9014033fffe73aeb9de760db6c76da2ffffffffffffffffe4db6d76dabfffffffff6dadfb7f6fff87ffebffffff423ffdb56d7ffffffffd4f
  | 0, 3 => 0xddf7dffedb7fafeadee0fff93fcfffffffffffffffffffffffffffff492423ffd20483fffffc92540ccb6dbde4924a92a400002492b0cc000003ffd20483f6db789254033ffffff2cadfb7f2fff87ffebffffffffedb7fafeadfe4fff93fc00b6dbdc002dfb7c0000036dabf
  | 0, 4 => 0xccb6dbdffff6adabf6db7adb7f0ff492422490952564924852480fc0b6db81b6ff5fd5b6db7bfffcfbbdb6d6bffffffffaffff5b6d0ffffff423ffdb56d7ffffffffd4feefffbdf6dadfb7f6fff03ffebff2ffff81b6ff5fd5bffffbfffcfffdb6d6bfffffffffffffdb6d4f
  | 0, 5 => 0x33fffe73aeb9de77afffe7fff2fccb6dbdffffffffff6db7bfffffcc9249cffffffffc549259248df00000000925204809000780014044249297f03ff003f2492bffff0fffffffe4924a92a492486492b0f3fffff29a7f8fe29fe4fff93ec99f3cf7bffffffff8ebaf7aeb2f
  | 0, 6 => 0x55e79ef7fe3ffe33fe79efffffa22fff000000000000924024900000b6dbdc002dfb7c0000036dabfbbdb6d680fc00ffc0db6d40000fff492423ffd20483fffffc92540cc00018df7df77ddf6db79b6ddfddf7dffe4924a92a482086492b0fffffffe4924a92a492486492b0
  | 0, 7 => 0xbbdb6d6bfffffffe0db6d52480f33db6c63aeb9de77afffe5b6d0f00000001b6db56d5b6db79b6d4f8892494bfffffffc0492512480f33492423bed20483bffffc9254022492bdd24a4a9292fff00926b0f2492401b6d20481bffff892540bbffff7a4924a92a09248649220
  | 0, 8 => 0x776db6b7f83ff003fb6dafffff044249297f036a003f2492adb7f022fff0009252048099247a4914077fffef64824a822492486492b044249297f03fa003f2492bfb7f0ddf7dffffffffffffefbffffffffffffffffff6adabfffffedb7f0334924200000000009248400000
  | 0, 9 => 0xf2fd2f81b6ff0fc1bffffbf27cccc00018c51462188500018000d022492001248000012fff0092400f2db6d01b6ff5fd5bffff9b6d4f00b6dbddb6f6ada9b6db7adb7f0ffdb6d6bfffffffffffffdb6d4f776db6b400000003fb6daedb7f0dd000ffedb76adaad000fc003f0
  | 0, 10 => 0xf26db681b6ff5481bffffbfffc0fffffe73fffbdef7fffffffff6fffff6feadb7fafeadfe4fff03cc11f7dfff8e3dff7f8e38e7efbbff0fedfdc927ffffc9fc0fbfdbff11410423bed20483befbfc92540fcfedfdedb7fafeadfc0fbf93fc33ffffffaebdff7fafffe7fffbf
  | 0, 11 => 0xbbffff7bffffffffaffff7fff2ff2ffff8000240900092482492800d00007e4900a02a4000040003022fffbdd24adfb7d2fff03ffebf0000000124805015201b0006c0322fff001248952552fff03ffc0f33fffe738e39ce738ffce7ff32efffffffffffffffffffffffffff
  | 0, 12 => 0xd00007f6d80f03f601b0406c33fffffffffff6adabfffffedb7f000b6dbdd24adfb7d201b036febf11e38e73befbdef7befbffbef6fcc00018c4104210840000000090ffdb6d6a4924a92a4924840000033ebae720820882209248608220ffffffa3ffff5fd7fffffffffcf
  | 0, 13 => 0x88000108014001880000100000022fff001b6db56d5bfff7bffd4f000000012489525526db01b6c0f55e79ef7fefffef7fefbfffffff0db6dbfe492dfb7e4000076dabff2ffff81b6f60d81bffffadb7c022fffbdd24adfb7d2fff03ffebf00b6d000000952540000036d80f
  | 0, 14 => 0xffffffa3ffff5fd7fffffffffcff2ffff80927f0fc09fe4fbf93ccfffd2fa2db7f0fc2dfe4fff03ccffffffffffffafebfffffffb7fc33fffe73befbdef7bffffffff6fdd000ffedb76adaad000fc003f0ff6db6b7f93ff003fb6dafffff0fdfc0ffedb7fafeadfc0fff03fc
  | 0, 15 => 0x77fffef7febffe77ffffeffffff55f7dffffe3fff7ffe79effffff0000000124800001201b0002400f0fc0f80927f5fd49fc0fbf4bcff0fc0f81b6ff5fd5bfdbfbf6fcf334924220800000209248400000fffff422db5b06c2dfe4fff914c334924238e1004038f3ce482100
  | 1, 0 => 0xf0fc0fdc927fafe89fc0fbf03fcfffffffffffffffffffffffffff33ebae73aeb8ce33afffe79e72a00000001b6db56d5b6db79b6d4f11e38e738ef8cef78ebaf78e32f33fffe73aeb08c23afffe6db72011f7dffe0824a92a082086492b0dd000d6adb76adaad000fc00140
  | 1, 1 => 0x11e38fff8e3cef3b8e38e78e3baccb6dbdedb7fafead6c07bf93fcf2492400925204809fe4f89014099f3cf7bffffffffbefbffbef6ff0fedfdc927fafe89fc0fbf93fcfffffffffffffffffffffffffffbb492423ffd20483affff492500f3fd2fa0927f0fc09fe4fff03cc
  | 1, 2 => 0xf0fe4fc8927f0ffc9fc0fbf03cfddf7dfffcf3cef3bce38e7cf3baff6db6b6db7fa482dfe4fff93f033fffe728a398e628fe4e7f932c33fffe73a839d823ab6da7fff2011e38e73befaceb3befbff9e76a33fffe738e38ce338f3ce7cf32af0fedf80927f5fd49fc0fbfdbcf
  | 1, 3 => 0xff6db6b64924a002492486492b0cc000000514200805000180004011e38e73aeb8de37ae3be78ef2b00000bdc0024a928000000002b0fffd2fa3ffff0fc3fffffff27cc11f3cf7b8e38cf7f8e38e78e32f11e38e738e39de778e38e7aeb2f
  | 1, 4 => 0xfffff4236d8952576fff87ffc0fffffffa2db7f0fc2dfe4fff93ccff492423ffdb56d7fffffdb6d4f00000001b6d20481b6db789254099f7dfffffffffff8ebaf7efbbfff492423fb520483ffedfc92540fffffffff93ff92bfb6dafffff00002d05d2480f03d201b000fc33
  | 1, 5 => 0x11f7dfff8e3cef3b8e38e7cf3ba22fff000000902400fe403f900cfffffffe4924a92a492486492b022492001248952552fff01b6c0f22fff295248952552fff03ffebfcc00018c71c731cc70c31830cd511e38e73aeb9de77aefbe7bef2fff492423f9120003fb6dac92540
  | 1, 6 => 0xf2ffffddb6fffffdbffffbfffff0d0000224900000240000400000dde38e73fffaceb3fefbff9e76afffffffedb7ffffedfe4fffdbff11f7de738e39de778e38e7efb2f220820000000000001040000000ffffffffffffafebfffffffb7fcff6db6b7fffff483ffffffffff0
  | 1, 7 => 0x1b249289254011e79ef78e38ce338e38e7cf3ba77492423fe920403ffffec92540fffdbfb6db7fafc2dfe4fff93fc44249297f03ff257f2492bfffff0d02d07e4900f03e4000040d833fffffffffff6adabfffffedb7f0776db6b7febff403ffffefffff0
  | 1, 8 => 0xbbdb6d680fc00da80db6d40000011f7dfffbeffffffbefbffffffff0fc9f94927f0fc09fc0fbf93fccc24939ff17ff18bf2493bffff00024929400000000000002492b077fffef7f83ff823fb6dafffff0336db633aeb9d403afffe7fff20cc14518c514731cc500018618d5
  | 1, 9 => 0xccb6dbdc516ffbfc50001b6dafffffffffffffffffffffffffffff00000000000952540000012480f11e38e739e7aceb39e38ff8e36affdb6d6adb7fafeadfe4fdb014c11e38e738e38ce33be79ef9e76a00b6dbddb6fffffdb6db7bfffff4400008400000000500008000d0
  | 1, 10 => 0xeefffbdfffffffffffff7bfffff8892494bfffffffdb6db79b6d4f44b6dbdff03ffb7ff2492bfffff66fff297f4bff257ffff2bffffff6ffff97f6ffffd7fffffbffffffffffffe492dfb7e4924876dabf00b6dbdc0024a928000002492b0ffffffffefbdff7fefffe7fffbf
  | 1, 11 => 0xff492423ffd204824db6d400000dd000ffe4924a92a400084002b00092494800000b7c0000000000fffffffffffffffff6fffd7ffebffffffffffb7fffebffedffffffc44249297f6fff6d7f6db7bfffffff4924236d8000036fff8492400aafff94bfffffffd2fff53ffc0f
  | 1, 12 => 0xfffffffffdbffb7fffffaffffffffffffffffffffffffffffffffffffffffffffffffedff6fffdbff0000000006c006d40492500000f88b6dbdffffffffc0492536dabffffff6b7fffff6d7fffffffffffffffffff6da4a92b6fff86db6b0dd000422db520482d000fc00140
  | 1, 13 => 0xfffff423ffd20483fffffedb540fffffffffffffdabffffffffff0fffffd6bffffffffffffffffd4ffffff4224900000249248649000faffffcbfffffffdbffffbfffcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 237 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 237 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 237 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 237 then wireAt i else 0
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
  | 5 => 5
  | 6 => 99
  | 7 => 887
  | 8 => 739
  | 9 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9b02e89f584d43ae7d0299c85161f1637467387
  | 6, 0 => 0x96a648ab94eefe019426f9b292c3d7fa8d216e238cd2397c8c4216868b512d7a8259f5a28138422a7bb0db3478e77e5a778c31e2736048c4721c5fa4715a27fe6f96d5ab6de8422b6c3b3ed069b40a3068f13b5b68c12fd0674139a961e1d45061c696c8604807725f5cf6305e2c18d75d10ccd55ccbcfde5c60a2d95b4696a74f2b79d24dcc396a4a53f7a949be039b46b58b92457344c04324c1463e8777f535dc3ac0359eb862358282a73304c47d3114d5162f2c36c42cdebed92a9f371b24d7ae0a2264a4d91db73ede1c62734a1a6aaf7718cfa1ef171fe2e416ed646b131c28820c9eb4a40c1d037607f1a3c4079c580a06153a7f0171a3a3013df824
  | 6, 1 => 0xff27c9cafde4b463f5d1cc1ef43027c0ede6bb6deb0e1964e44f8ef1deedcddfddc01589dd71b5dddcef601adb0d352ed21db516cfea9b45cb746d4cca3e4e35c2ac89c0bd3b598bbc5819fcba44b38eb7830234b6a0c2e2b5d819dbb51b96c0b17cad53aa6db112a801e1eca680a039a54adb74a5138cd4a4fd10fea15e69019f1f868b9d3e1e6d9b2901cf
  | 7, 0 => 0x107ee145102dac32102bbd8d0fe849b20fa664460f7aad520f6004aa0f59536d0ed0b87e0e9dc66a0e5f39360e2fac9c0e02eb100dac57240d69f8b30d5877940d2eb4f20d2401d80cd582ae0cbf33ea0c51f0e90c4aed7e0c451f2e0c33e2950c0f1ef80beae6200bb16cc90ba052fb0b4e86960ac3c2f00a35e04f0975d7d208ff991c08ff05a50891d3ec079d593f079c6dbe0792a65307926c2e070298d906e3e43006d8467d06c574c4069e1f07067fba65067b72fa0653c13a05f64e7405936841058821c30562d82e05018f9104c274a2036ac188034829b802d6b5970285c8da028558c90184448501701e9d0123e4ff00e7463600e3454100957acb
  | 7, 1 => 0x224850102239875a21f97daf21d7fe3c2141864720924aed208cfc25203bddc52014f6c61fdd55ed1f989a2d1f83d1e61f732c101f5c86281f0ebbb21ed1c1a91e2f2aaa1e107f421cbbb5681cb601891caf01861c9de1971c669ad51c1b4f211bf79d9a1bf5e1041be46c4e1bad57cd1b8667f21a42a17d1a2a8d0c1967a65a1931313f190d62d619011df918c4b5bb18696a6817d3ca00175f864b166030cc16266467158a5a4a153aac8314d8bc5c1475d86e13fdc17713fc2c51139f8e6f13525e1413070f6812df202d128ee42e128d62b51247350612344f22122b4304120d0f3e119c0c821164664f115b715010e7060f10d0e74110b7f35f1090d493
  | 7, 2 => 0x30be633530b1fb2c30166e86300cc5472fc3c1782f7ecce72f3605002f2d41742ea2529b2e9c40832e3cf7822e2d98992de1a7bd2dc2b55f2da938602d8598e42d5eedfb2d2889fc2ce5ecbd2cdd6e902cb24ee02c7c665d2c76e7bc2c46766c2c32f72c2c1b62002c17689d2c09cb8b2c0181db2bfab0cc2b7bf0cd2b0bc7d12b03ffa72a838c252a6230c029ffda8d29e3487529d8b8d129c92c4f28e7344628b5ac2028ab2607289e16f428727a44283e12892839bed8282954b6279f9479276fbca3274327e326f7941526a08c8e268b58172646638625b64e9e2551c1ca24bed15324a7126b23bd7fd62378220f23622185233bb58922fa8dcb22e2f89f
  | 7, 3 => 0x4539ae0844d3e57c43c02be1439270b442e6a7be42d148494295c213427d6d00425cbab8423b2a0141c2a77b416f5210403b1c194019330d3fbaa9753f8ec7693f0b15ba3f0622db3f0028873ed3e4373ec585cf3e9e3d9f3dff59f23d6d90453d53b7463cedf6a93cdabede3cbc45483c6d393f3c3132a73bfd6cdf3bd3869b3bc25cb53b8dcaae3b175ce43ad32eb03a9350d639919f96395d73d2393070e13927368d390a1faa388028663878e26b378495cc3713150136e9b4de36e2e5b536a8967a3652973f36289c4535d2ac5935cd645935ad2d6433b070ed33a2557d336456b532c56a4231aae3a53194ace83190742431400f6730e2f8b830c18748
  | 7, 4 => 0x5bf108185bb272975ae63bb05ada5d165a459efd5a3f1ea55a03fad359f643b959809cae58ff78935821f3d657d6bebd5785014557836091575d120a5756bf3657105f87568cc1dd5638337355fe111955e5f96d54c5c3a154738fe254663b8f53f4d42853d021ab531d9966521ba06851a1f3b5518d2655514be8835149e0dc513ee58f5042e515502950cc50196fce4ed009f34ec86d5b4d9b1f0e4d3e1ed84cdeec904c9d99454c940c4e4c8a0abe4bbf117a4b9524194b4b224f4b38e61c4af7ca634a80849f49dd75b7496e25374966a7df4842a79c47ef5231477cf75947670017471b1eed467018b646666d02461875a54612e8ec45da05c4459003fa
  | 7, 5 => 0x6ebc60626ea2cc196e41d2746de78ef06da2c4976da1d0876d835fa16d25bd346cf638bd6cf2899a6cd6c8606c79d2d16c5f0b096bc834e36bb604016aeba4d86a5d6d8d6a4678106a0c04bf69fc76466938c57869031bbb68e3348068c12fd06881d3436861f1276819602567f8662167a26e0d6770f194675cdf6966c92d04666906cc652ef95764e9940364e4a61b64d3b5036454d96c63e0daa3630a18df62fe977f62d1bbfe62ccf2c46201d322618cc279616d90ec615a5d37612fa23b610e0eaf5f5e1f115f4b392d5f2c42f95ec9c80b5ec12da15e0842b65e0501665ddd122b5db4ed4b5d38e23f5d0ccdc45c8581a55c51bbdd5c19f3645bf9ce31
  | 7, 6 => 0x8141899c8140228c80c75af880b9fb45806297bd8029c8117fe70c397fbbfeb07f16c98d7ef590db7ee09cd67ebd748f7ea358697e9f91a07e36f1407e0913087d13eaf27d1328b57cff4c067cf9946c7caee35a7ca5710b7c8e66227c23a1f97c09507f7c0287a97bae49da7b7845cf7b643d287b2246947ac0226b7a6a83657a2bede4798842d37928ffe178ead5657897571878276393776d562d77475998771ff85176db9df9768812b47679e2cb762ea21e7609b9cf75a999bc75997a107595d43f7567283f7538e7a8746a552e73a2ad45739859d473405c5672b15712720bcf6a70ed560c70abd6ca708c04e0703e3a6a6ff9e2aa6f89b9ae6eeee847
  | 7, 7 => 0x91a16909919a97cf9162ab0991607a0091318d989110daea90f45e7d90a7af9c9091d9d2903084ac8f6d02cd8f1e234b8ef38f198eec82708e3dd48c8d5206248d391bff8d3765298d32f1478d289ce68cafb00e8c85d2718c3f7de58beace428bcf54e98ba885288ba4d5568b4205528b41456d8afb01f28a6c67b38a4cadd08a206f6189b400be89a815928959ec9e889a5c2c8882b637880948ff87f5ddf086b91bde86b339ff867a8758866e456e864c5453862fafed862eae2a859142d48550838c853af10a848f9194847892e4845e76be83b60a8a8395fa1283226fb382cf09478285c6918241002681c5efae81bda5fe81b3e3d881b2137381ae02be
  | 7, 8 => 0xa59c86faa5414124a4f402a5a4dddfcfa454e127a3fbf24ea3dc047ba2d7f20ba2d4b0bba2849ca0a2754b28a269bdb0a232df28a20951b7a2046c54a1bba7cca113d58ea0fc0317a0c97d86a045b5dfa03f6afba016b7669feabf7b9fd1fba69f73db939f7181e09e9860309e62d28e9e40d3f99e3579fd9e103f359d693aad9d1cd3b69d1992669cc97e4b9cbc98229c8253ef9c54b09a9c5450049b78c7539b0e5f319a7c02f69a552cae9a383f6a99eba472999572f69987449c9908ae509757991a9741ea319737e8a1970770f09705bda696999245960ed42695fa8e419412f55d93da54a193ca37659329b468926ace639254013c922ad53c920711b6
  | 7, 9 => 0xb745e89db665f7e0b6348951b5e996d6b5cf45d4b57b861fb55bb435b5371cfab50de9bfb487db9fb45ab998b39a1a57b34acaf8b2df2d80b2c32d25b2b73e45b1c9d59db1a32fb5b12eba5eb11c225ab0f7c4aeb0e010e0b04626c0afc067caafa095e0af52cb6aaedbb414ae98a93cae96334eae5f719fadb2e3d5adadf519acef2883ace5c93aac9d4b7eac432d04ac2d1129ac124d99abf24759aba21d90ab739c09aa393c06a9f54c86a975b853a964a337a93de178a92095bfa910b83ca8cdcb30a8c8c70fa8b2df49a84c7657a830697da7f7c580a729fa1aa70d2dc4a70604ffa6f0698da6eefa16a6d67604a6b6a45ca696b787a651fbc7a5b7e5e2
  | 7, 10 => 0xcb9fec7acb67d928cb4ddb4bcb37e1d1cb312bdccb214f4fcae3e5e9ca1b98ddc91b24fdc841420dc7dde41ec7a06190c77d6521c6e1bd74c6b0a363c6ac3bd8c67ed741c639282cc57f804cc57678aac56630fac4c92326c4842ff7c465a25dc44606acc4106828c3cfae4fc2ad4645c1d53d34c19d0f9bc1894602c18604b2c1609695c135f097c11c134cc0e45179c0b3447cc057779fc03691f8bf2e7b8ebee87542be57f228bd67066dbd492427bd339cbebcd3d575bcb49530bc30021abc1796e1bbefa7a6bbc40b66bace1b3bba1b9cc9b9c482a4b8f8d12bb89cd3d3b89a4bd5b88b34cbb850a27ab849d5beb846c6edb7abe818b78e6097b777c4cf
  | 7, 11 => 0xdade628fdacbd15adaa0fb9dda78801eda6b6eeeda35eb6ed9ec8cf9d969bdaed9521e35d8c02ba6d8726130d83dc38bd8034276d7b762f6d74b9fccd729c89ad72631afd7244ef1d723b091d7227789d682427ad6724d8dd66399a3d61f5ae6d600ba5dd5e50962d58f0a27d48c7846d42cda16d41c4f4ad40d082cd3d6489fd3c5372bd3bf3db6d3885ee8d2a1eb78d202a09cd1b7081dd1896aefd1834255d168923cd10f2d3ad09f043ecfe00e55cfcce651ce135fd6ce0f70d8cdf549fdcdcb1680cd3f3d95cd3d5fe9cd27f3c5cd24bdf9cd1e1aa5cd184e09cc8bc1fbcc669e25cc6437cccc61c1bbcc478247cc446739cc2db398cbf93ee8cbaf31f0
  | 7, 12 => 0xede06791eda63b9ded853575ed828e9eed71f378ecf442cdecde33eaecb24a37ec6f1ed8ec0c0acfebf9a96febbf6fd7eba62559eb5b6847eab87239ea7fd989e9dfdecfe9d2a346e95de944e94558f2e87e4c4ee825493ce7f9ecdfe7c77049e7911db5e78badcae776c717e744fa7de731d286e7028e7de7014dfae6d02b6de63e8b1ae618b202e5eb0704e592816be485ba91e3f43fd6e3e5fccbe3ce679fe2c829e2e2a2270fe2134819e1c871a9e1477028e0f8803fdfcc4edcdf58acbddee55677dedefa8addf25f6fdd3bccdadc9f5b07dc83ecd8dc71d6f2dc5accf1dc2a6991dc185a64dbd56cfbdb6e81a5db5d7a1edb57c61adb126aabdb089521
  | 7, 13 => 0xffdf9f6affa51c9eff4bb2c3fe427481fde618fefde203f5fde20363fd8d0b63fd84175bfd41744efc821ce0fc792c06fc6ba056fc5978d2fbc92630fb70e3a1fb3647f0fb2c27e1faa3e4defaa106b5fa86c0f2fa0e844bfa06cc4ffa03ea7bf9b11091f905cab7f8b10098f8a2bf48f84907b6f7aedcd5f77f7b02f6c1742df6be1b59f5e99d22f5d189f5f5cfbdb3f5636062f48dc47df44badfaf3cd8e67f23eb278f23e7812f10cdba5f10c4031f0ffd9aaf0cb72ccf0b3f493efc08131ef76f47bef564f34ef505835ef237065ee94a760ee5c41c7ee573222
  | 8, 0 => 0x13172ba712856fbd127e084312621fea1203cd3d12034bf411aa665d11984aaf1134d98b10fb98ac102bbd8d100f19a0100673930f3fa5900f3ad1d20f0eb80d0e6e27760e1ba54d0e0815b50df8ccb50ddbe2190dc3730b0d82bce40c773f860c5d09e50c0d30c80bfe0a830b907baf0b2a663c0b0609310a7b81a90a6e173a0a4627ff0a2c15650a1fa6d60a165c04091c8009090539cd07db97c8074f5184072f7f9a06f8520306e1b524069910f8068a02260681adb405dedabf04d9263804c06354048b09aa040b579703c5ab72039fa6b5030285c302b2e7c0021425eb01dbcf08011ae94c00ddf2a300af7f79007ff0220067243900274461000a0205
  | 8, 1 => 0x29c14690298a64c92946da27292cd5a028f77bf628e43b1e28d33cda27dc96a027700177265163082629e4ba2603f20d25cf8ed2254a64ef25050bbd24b741472406283b23d66c0123d4433c22e2f89f22cbe4a52272cfa322722fb3223364cd21b11340209f67771fa9e4991f598dcd1f233dd11f1de2f31ee09f861e7a9e281e6e8b4f1e4a28f41dedaf2f1d6cc1251d29cf891cf51ab41c726da01c4f9d401c4f95081c21cf931c0e35fb1bfa5e071b5837d81b1e971e1ab270b81a8bf4d21a80a4a91a1f675619056fde18d98dac18d249fc182316f11795e897175364fb168f19c1165c071914e4c63814d87607144d75e413d5d6711398ef5013741cbf
  | 8, 2 => 0x3e27bcf73dd3d1193dcd74d43d79f0be3d4653de3d421e443cecc7523cc3a4413c82caf53c72e43a3c47a3c83c1a0eb13bef7fd43bec44403b860e3b3b7a38d33a9b4ae03a93fdb63a639c79394fb8b43918c5e238fa1ff638d659e238bf936637839df3375cae6737480a6e3740a3f83674907336703f893665029135758c3a351f4ba5351f28e734f24128346eef693415ef49340a2dc333fa8a6f32c6f1313271372f32624d2e321af59831cd2cc2316461b03157935130f8a7682efb36e42ee480802ecb0af82e8161812e5ad0f42da938602d8fa4172d3e919c2d3767d92c54b4db2b7606152b6edaf12b1250252ae4618f2adb030f2a709c152a657186
  | 8, 3 => 0x5464510053af9a6d5398c6f2536d36bc53580fea53166aa9530624a652d9dbb352c7434052bb119b5288adbf5259d3f651e8ca485193eedc5169f3c25148bef55146eedb4ff6b4164f47666b4f402cf04f3dc68f4f23b3f54d7b386b4d1f0d0a4beff0934bda97b44b8bd0864b7de2204b1a6c944982a83a48f2133348c7664a48c49ed047aa86504750e8494729fcca4719203d469f0ce9466ec9ef465611ed460f732745db167245c4a49d455186bb451304ac44fde1ff44cc331244bce07c44a1f91243cc671743007ac44210a9cf416b83fa40fbaa5140c24e17404f1c0b3fb432f63f6bf1183f565a033ef803273ed3e4373ecab33a3eb9d19d3e95daab
  | 8, 4 => 0x670c27f966f0219066ef426166a83bea668492776673a3f36633c4bb65c297b665b7cff06589e6d0650d018564fe0ced64e8453c64b2eb9263e0daa3638c7ff96388f31c632f3cb562ec7d2c62e4a8246252acaa61ef8f4561cbcfb861c4ca0961ba2ea661aab76f619d587e615cecf961437d3a611f4c956105d48b60e2837260de9ed7608c27d85fdbcaf95faa0f485f9c88fb5f2c42f95f0070025ec4e5225e76f40d5d85382e5d2be6265d2251fb5cd9d4965ccd19515c09abb45b642e405aec5f875ab1743c5a659f515a3189ca595bcad859241ad35843cc145759a0dd56f6dacc56d70d6f55802c59551bf51d54c439e754b2751154acda40547a381d
  | 8, 5 => 0x7c35fc257c112c327be224367bc5fc4b7b34b1e67b0410d47adff66a7a915ed17a8977857a73dcc57a71e2597a5260d57a4a86af79fcbc3979eed83c79eac4a479925e63796de2c7789c2ad67761408c775fe21d7703944876f5200b769239d87610422375a33844757c98e975799391755088bc74a1af3c7433b9e774202eff73f2d574739aba4d733f0d8f731551ac72ddcc4d723112c2722baf2571e3484c71246430709007b3700d6a296ffb47d66ff842d26fe334a96fc23a426f9042026e9f6f316def1a866ddf9bf86dc9ac696d7021b16ce1db266c6fb5386c3fb0cc6b6945db6aad1ab569f7689d69f4777369a020e9694327da686b79bd67c38335
  | 8, 6 => 0x92b76c1d9292db569258643392251e76916cbbed904481bd903fd50c8f2793da8e8a72468d6196138d2ca4e58cac0e998ca08ee28c376bfc8c2c63ac8bf9ac1f8b313f378af104c38aecbbcc8abc432d8a80765f8a59084f8a2c30a98a1e349e891d8b73887fc317887d9a7e8870e3ea878f7c00869920c38679d8ee863e8dca862c0e788538221a84515c62843c7a35843c1303842e0a2383a7510f8335bccb82912c53815e91d781544ac5814eb243813494a080f8674380bf2f2980761e008033a9f3800163fe7fd0a08c7f4e6f717f3218677ee18e567e64327c7e5546467e439ce07e29b6107e1a41d17e1902957dd54d407d6c23487cd1c3137cc8d37b
  | 8, 7 => 0xa9aa8a22a990779ba9663719a930dd6fa8adeb37a8836763a87d0737a854886da7b45779a787170ba7451c10a7325707a6c36e48a69ea38aa641cd3da6132c8fa583c668a4c972f6a4219285a3bc95ada2bcd0bba1f93924a0580e3a9f7083209f665d639ea809f79e80c2f39e7fde839e6b37349ddc40279d99e6009d7dd3be9d74f3089d68ef7e9d5b9bb69d4346a79d1eedb49c8471599c2db8489b2729919af4a6149ac5a49b9abbdf9e9a24df7599f3538199eba47299e605dd99d191d8999d40fd9953801d98a02c33988a940b9856c76d980b978697a08bf096c7ac3d969dce7696598bf09609484e95dafd7595a5e4029474a5f3943c37c09430861d
  | 8, 8 => 0xc57678aac51ebd74c50d2899c4852277c42f1e97c401c7bcc3c94e1ec397ce49c32161ebc24a4dcbc1c961a3c1a17268c0b1d38bbffa6377beaa9bedbea0b357be9151c1be46a967bd29a123bd0b56b6bca76cc7bc61b383bc493651bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba193071b94a71c2b917cd8fb91526ddb8fca74cb89cf869b7bcff6cb6ec6992b6e1f9a3b6b87180b6a9a102b5f3d32ab5295263b3a73663b36f1e86b359fd8cb3415c51b2716118b1835a13b0ba412eafe6373aafdf0f0dafb0dd90ae97cbcaadb40031ac905a35ac857047ac03c689abb3b26eab8343f3aaab0016aaa5def9aa8f5ebaaa57ed2baa2928b5a9dcb0da
  | 8, 9 => 0xdb22e5a3da3e4308da3bba91d9ce1a0cd980a4dad9572f2ed8a058a1d85ec19bd76b586dd74a8cf3d744e4e4d7202886d702bf77d64c5e49d6324223d56e1b5dd56a2110d553ab03d513ef94d4a2d4acd45b9bcfd4029aa7d3917163d300a4b9d2cc32a8d1bad79ed170931fd12c9509cf2bfc21cf2a06eacee4c0d7cdfdc547cde7a1accd8669b3cd75390ecd4c1134cd1d64afccf611f9ccb1442eccaea0ebcb9ed109cb9127c3cb82b72ccb4a5d35caea6e3dcaada87dca6f605dc954b4f9c93813c2c8fe0049c8abfc00c88e04d1c8056c20c7b2b977c78ef939c77f12c8c74fc98cc701aeafc6fce2b0c6961c3bc5d12534c5d0bc2ec5abd254c57e8c6b
  | 8, 10 => 0xf29d48ebf1714c2bf16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af031a44befced22eefa22a00ef7f5168ef56e089ef463ff4eeeb9debee9ef714ee287bffeda38237ed4cb68ced235708ec7d476eec49cb77ec353e28ec02065ceb9a0147eb6e52dfeb693e5beb2abf7be9ece1f0e9c11186e98d012ee955a311e90c618ae8083267e7b46f4be7919837e646e807e5b9d19ce5b3348ae591dc4ae4f1973be48b24f7e43e99c8e37423f2e2b31bb3e2699555e1b418c1e1424fc0e05891e7e052c65fe02ff8c6e0119ff1e00c7aa9dffc3c88dff6d8e6df632782df40a40bdf39d17bddbe99a7dd2676c2dcdb46dbdcae7700dbed03a1db2bf2bc
  | 8, 11 => 0xff86af3aff4ee851ff1600c5fea82cddfe02d276fdae81a5fcfd74c7fc481500fbfa4a8afbd7cab9fb8c9ad2fb7f6cb6fa8ae9a3fa4cc15dfa3b72c5fa0434e2f9a74440f98187cef9073b8ff83aaf27f8213c27f7e6f7f4f79aa205f72e8184f6b1a46cf65a6128f5cfbdb3f589f083f4ea3e47f4d53b27f4abbd70f4a87c20f4985f28f4586805f43ab31c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4ebbf6fd7ddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d475dbbe84328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b82080c60200424d8104c00002ab2820980000c936041301000004a08240a00078d8104c000000000000038000004854201000002098840200000d815481c0084b08869808000025011205000002a8a840200058d8104c04006e0b20a9808000005454201000aa6c082600004241a434c00000001c2a1008000000000005001b8c090a6000000000000008006e0820518080000000000040021a6c08260200424d8104c04006c9b020980000c436041300001b82098860309670414350023a849b020a00000dc60455301
  | 1 => 0x1b820824600000001615080400629b0209808001e360413010000020988400000000a150804006e0820318000000424542010002c84a1a600000000000000c00e0a128698000109434c53000021a0d21260000354d8104c0000001a820901800814350930000398c0a0a60000000191508040020a1286980000dc104123010002c6c082600000000042041000000822a100801096110d30000000c08aa40200314d8104c0000000000000080000000121060033820a1a6000037041028c00006c9b0209808011d620d5301
  | 2 => 0x6a9a8402000000003841c000002c0310000000064d420100000ca08240000000d8104804000008286900000004040a200000000a82c40200000d8104800000000000004800000580a201000000302440000000c9018800000032a20900800000000000800000000aa2080000000204410000002c07100800000000a1070000000000000000001a424804000000009082000000540e201000002a8a840000474d8104c000000000000030011d620d5300002128680c6000037041350c040084a1a6a9800010d63109300
  | 3 => 0xaa2020000000058404000002c20900800001040e201000008482c40200001814248000000032071008000003812201000000001420a00000c5310804000018a62100000000000e103000002098a402000000042440400000004288380000605052000000000188200000011905480400003020b10000000404c5200000000b01c40000000410188040000308869008000001812201000006a9a8400000000a04880400000002a8838000003812200000000000c20a00000c9038800000000003081800000180e200
  | 4 => 0x301c40200000950188040000000050818000065509201000000002420e0000000038410000019203100800000000a1040000020814400000010d018800000030a0b1000000000006101000000b024402000010d314800000022a05100800000001610700000c221a400000004142480000001b00a90080000000c1104000000b202400000000021441000000322a100000004250d2000000086814400000010105880000000822a9008000000101107000000a82440200000814348000000000088828000000011103
  | 5 => 0x6281440000000000384000000000090818000006841201000006a81c4020000016104800000010262900000006540e201000008498a400000001a42480000000820b1000000000016104000000b22a40200000d5018804000002a4a9008000010412201000000001c20a0000015324804000002c86900000002540e201000000002420a000000001840000000340a9008000020509200000002098a40000000c9038804000002a03100800000581220000000209a8402000010d0388000000192091000000042515201
  | 6 => 0x869aa400000001642480400002120710080000620d5201000000b18a400000000010440c0000212629008000042406201000000010220e000010101880000000b20a900800000540a201000004a824402000001542480400000140710080000604c420100000648244020000000038404000002c40900000000580a2000000020814402000001642480000002026a900000001050d201000000301440200000810588000000232071000000063016200000008482c4000000041424804000002a6a900800004250d201
  | 7 => 0x4080c40000001150388040000212031000000005855201000006a814400000001903880000000000000500000028d4201000006c00c400000011501880400001b00310080000204d520000000849aa400000001631480400002126a1008000063109200000002080c4000000016018804000000020882800002641520100000c0988400000004135480000000002a880000001540a201000008081c400000018d42480400000000b08000000604852000000084a2a4000000109154804000018a051008000035412201
  | 8 => 0x6281c402000018d424800000001409100000003140620100000408244000000109324800000002c86900800000010910800000ca00c40200000d910480400000820910000000104c9200000006281c400000000015040400003220b10000000104d5201000006280c400000000a038800000003486900000004340a201000004081c400000001635480000002120710000000058d4201000006c0aa40000000d825480000000824a90080000104c9201000000301440000000410388000000202649000000005515201
  | 9 => 0x8681c4020000016254804000002c649008000043406201000006a814402000004115480000000aa0910080000424d520100000c682c4000000041454804000018a0910080000054d4201000006a81c400000010d424800000001c6a1008000010416201000008492a40200000d5018800000032a8490000000424c920100000031a8402000001632480000001b22090000000000c4101000000d082400000001515480400003120b100000001540e201000000a98a40200000c504880000000aa031008000036415201
  | 10 => 0x1aa200000000041440400000000908080000000c9101000000020a200000000010440400000006a0808000000115101000000012a20200000003244000000000428800000000085101000000002a20200000000284000000000050808000000041100000000021a202000000020440000000006a8808000000095100000000002420000000004244000000000808800000063416201000000b1aa402000018542480000000006a0800000020485204000006a8244000000012350804000002a8690080000620d5200
  | 11 => 0x11510000000000a8200000000031440000000008688000000000c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4018080200
  | 6, 0 => 0xe854180a0e000361a0c8602e0c0b05414000a04c24110803c1c0d0602c14090401c0c05
  | 6, 1 => 0x50945e15170b4100a140b01825158a83a29000a04a2713094482311084400a0507c141e
  | 6, 2 => 0x218308428208002a401f8f87a001e030763a000a072381b8d86a161a0a0660a190286230
  | 6, 3 => 0x1188a44
  | 7, 0 => 0x1297cbc5d2e16cb44b2c960ae562a950105329144a04f051389a4c259289208051208e0a
  | 7, 1 => 0x3a09c3273391c4e06f371b49c5636064a06b129a8d24e340b8ce663292cc86331184c050
  | 7, 2 => 0x281509871432149c684220d04813d159007f3f1f4f8083d9e84a793c03032773b154a075
  | 7, 3 => 0x36995264b3c249228a48155060827a3c148e46820548c2fa2c9678451243289341551087
  | 7, 4 => 0x2816d44a14d12cb0533ba813e9e12a7538562826d009a4ca61189741a584a9512828c694
  | 7, 5 => 0x3c1e496af5713ccead322211aac5589554a9042a1345025a9ceca640a9496a424a30d4a3
  | 7, 6 => 0x54aed74b905228bc255c04d6e792aad84ab55a2cc14b2271851c4c30211628f5813c1090
  | 7, 7 => 0x6331496c461864100a4f9411cc2281b5288b60b017ebe1b2257a9b12ad0cabc3d140aa55
  | 7, 8 => 0x6bb5818a86ab51980869b48b85a44121a2d067b3892cd6625d964a57b29928a063214ac7
  | 7, 9 => 0x45359c2d2253816c1925b7d8e7c6f1a5ba4b6e154aa502ab6db4d9128d9a86a6c220f455
  | 7, 10 => 0x75a21d45e748284a6d38ba04a553d39da825341e9cce5283917454689f5c62709b884aca
  | 7, 11 => 0x778312cee500d8a04b31ad04ab066bb4b4da2f20d94662e3b0ae2505194aa0c0c92cbe78
  | 7, 12 => 0x77a40e28d7e141f6fa2bbe560c740be0f2557bbd936f526955e877273cde4cc48361e2f0
  | 7, 13 => 0x3b40d1ca94638e05012593c9c986b400a05530bfd08193f0b8cc251b2616049273f9fa55
  | 7, 14 => 0x25b004aeb82bfc104f2ac104a8a403f4a0d75f13d344973a5136ed3a1e4148b24af1c808
  | 7, 15 => 0x281f95e2586c30924b4434118a80409616550526e148c81939dd098441cda25830944a79
  | 7, 16 => 0x77b1cd42a153759cd77e95568fa6744d40b628170b5122eb6223102843ce2848724c94d7
  | 7, 17 => 0x51b44a08281ae3102689f0ba0a6f1404e088b82a13165d154a0d233a762a7a2ec50be25
  | 7, 18 => 0x8db94bcca0633968557fc686c6d099a5faca25830a84b35a9568192a94135190c829a8cb
  | 7, 19 => 0xcc814a9d3ac7e1cbd2f478b44a12bb9989f6135e171d2512c191c8193212d5668649084
  | 7, 20 => 0x4d2c09726929e44ae32717a48594605968812b920aa9025942464c2699540cb914843266
  | 7, 21 => 0x412a4aa36961ae56507d154d20c3ca911866951d8a07e2eca4140c9449ca0a4328ba2a66
  | 7, 22 => 0x2aa6c96259994264553427e631b4382a605c7ca31262525bb65eab36a0d792e6bcb44abd
  | 7, 23 => 0x6844907380512d2098421d414500517d269a5a12cf0509b940b4550522a6ca59acd23a0a
  | 7, 24 => 0x4c02a78ad4daa956ee0413ca0556c4ec4a55453948eda05231273a454e4c0c0050644a8d
  | 7, 25 => 0x84afa80d1152a8e227383e892259f89496d2422927c8d6bbf51ec7060227a605a3764e25
  | 7, 26 => 0x31a34a0ce12d213e506151c100a25d1920610c9405456a2b5289433413cf542a09742608
  | 7, 27 => 0x1f84b3a2a8944e4b7720196655a23c9298280954a550414d8074
  | 8, 0 => 0x675513753a4820a025a91fc32cea8d40a04b4a2509d4f0453a9b4c6752d294a455241472
  | 8, 1 => 0x4a52aae8c2855aa250728643208a592c4ace06540115338d4d287eaa92e9745391259c7e
  | 8, 2 => 0xad524a019053969c7ea9d26b559281c6500a0452aa472671f896654d020ab4e04022b0e5
  | 8, 3 => 0x67094a15dae8668a843f0daa2b41b57698194a12eac94ae09514e55f548e5510c822a15b
  | 8, 4 => 0x421f810945f1fa9a55a4d619c25a90641072af3968aaa55066a74e5a5703250a5536ba4f
  | 8, 5 => 0x39568102525d4497500c8206c193f541d250a8250e20855138e40cae894e35f12955ca25
  | 8, 6 => 0x453518e55552ab4d73f9c6c0502a822b8255f54c334aadaa918cea502aa2255f022aa50
  | 8, 7 => 0x42339ae19040201552a5d4d54195f524a0846722aa46f67550ab523f8d9289aa72529d4a
  | 8, 8 => 0xb09c909280cb96bb4f74d2eae4b04065549427064335f045297d560cd269e7ea9d683351
  | 8, 9 => 0xa8820ff594a094114915065ca25ad5684a50a5030e4e51b06624bea4d5410195a33ab425
  | 8, 10 => 0x392fab55d6b9bca00a24866a008ae941ae554857554084d064dece4c588100c2f230a15c
  | 8, 11 => 0x25d2920195f25018e5060644b62ab0659c72af155ca080cd7a964b0555ca0aaa813d294f
  | 8, 12 => 0xc92c4b53a856a9cb4a90da940c0caf99d4ba8096ba083f0669cd7748644a190454cfcce
  | 8, 13 => 0xa953a9a19a89fa954aa7096a01904528aabe0cd74e560050669c50b0240fc4eac57e94aa
  | 8, 14 => 0x454eb362a88d896904d156b455a633a97541b022baaa72a41088c3fd8d154e25822c294
  | 8, 15 => 0xad13ce472b0d25ca7e5f140107e8924224493925154beac2a9315d2812c100a2858dca08
  | 8, 16 => 0x5574e465a9864aa9428020bc19a4d7010b4a893aa23626251cb51ad0669650044a06cbe
  | 8, 17 => 0x3f54c180c32b38a09b4a260fcce2f1404a720425014e50406410940c930320a3fd8e9e19
  | 8, 18 => 0x5555cfc08040969250b0a289e0c281fabe0c2a820e54b2492d3153041caa02528584fd4a
  | 8, 19 => 0xa92509825a92a8324b55592b64cac822934bb053ac436ad1f8114a25d40aa4ba89569608
  | 8, 20 => 0xa8d26b0aa4a54498083f132a465aeaf832d732d74334e05394bc9bb09ca94be2f2aaa75a
  | 8, 21 => 0x25c4aaebe12ca2c0503926293532ab94ca0a391417cce2ad74e2ce551789750af2503354
  | 8, 22 => 0x4dd66a5645502a969b3f12cab64729569c4f28022ba08a5544324b24b384b50a8942b455
  | 8, 23 => 0x54c9650
  | 9, 0 => 0x1292c102525894962512894964b128944a2512894104b25894324b0c92c3208128943219
  | 9, 1 => 0x12c96081292c4a4b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 7 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 5 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 6 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 8 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 9 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 10 => checkCutEntry dom_93 roots_93 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 520 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 308 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 308 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920932414130139761725749067776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111465__k11_aux

theorem PEqualNP.Outside.V_meta_111465__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932414130139761725749067776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932414130139761725749067776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111465__k11_aux.upper, PEqualNP.Outside.V_meta_111465__k11_aux.lower⟩
