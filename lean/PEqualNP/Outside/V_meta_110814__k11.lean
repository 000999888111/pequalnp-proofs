import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110814__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffa0a0a000a000a000000000000000ffffa0a0a000a000a000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000c000c000cc00000000000000ffffc000c000c000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffe0a0e000e000ec00000000000000ffffe0a0e000e000ec00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (29, 61), (29, 93), (37, 101), (45, 61), (45, 109), (48, 112), (49, 113), (52, 116), (53, 61), (53, 117), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (69, 77), (69, 101), (73, 77), (76, 77), (80, 112), (81, 113), (84, 116), (85, 93), (85, 117), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124)]
def r1sG : List Nat := [13, 29, 29, 37, 45, 45, 48, 49, 52, 53, 53, 56, 57, 57, 60, 60, 69, 69, 73, 76, 80, 81, 84, 85, 85, 88, 89, 89, 92, 92, 96, 97, 97, 100, 100, 104, 105, 105, 108, 108]
def r2sG : List Nat := [77, 61, 93, 101, 61, 109, 112, 113, 116, 61, 117, 120, 61, 121, 61, 124, 77, 101, 77, 77, 112, 113, 116, 93, 117, 120, 93, 121, 93, 124, 112, 101, 113, 101, 116, 120, 109, 121, 109, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [115677113175408]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x606071c4
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303030303030303030308888888888888888888888888888888b3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300808080808080808080808080808080833333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc631cbc73f318da736bfffc000fff8003ff0ffc6f83e0cf837000183063fffffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b5cfd73f739daf76bfffeb72fffaad7ff0ffd6f83e8dfa3752958f563fffffffaded
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (26, 58), (30, 62), (30, 94), (42, 58), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (70, 78), (74, 78), (76, 78), (80, 112), (82, 114), (84, 116), (86, 94), (86, 118), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 30, 30, 42, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 70, 74, 76, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 58, 62, 94, 58, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 78, 78, 78, 112, 114, 116, 94, 118, 120, 94, 122, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [94790436665968, 59503924899898, 112382891145840]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2ad9c6be
  | 5, 0 => 0xeda70b8b52132857
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0111111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aaaa000000000000aaaa00000000000141414141414141414141414141414142200220022002200220022002200220055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1f582d8885
  | 6, 0, 0 => 0x2ceb06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0de07f368da61b7fffc001fff0003ff1ff8e000001ff80c731cb9c6d300c04007ffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3e8fe97f769daebb7fffeb71fff6adfff1ffbeadeb71ffb6d735cf9c6d721c8ea97fffffff56c9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(13, 77), (14, 78), (15, 79), (26, 58), (27, 59), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (39, 103), (42, 58), (43, 59), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (69, 77), (69, 101), (70, 78), (71, 79), (71, 103), (73, 77), (74, 78), (75, 79), (76, 77), (76, 78), (80, 112), (81, 113), (82, 114), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124), (96, 112), (97, 101), (97, 113), (98, 114), (99, 103), (99, 115), (100, 101), (100, 116), (102, 103), (102, 110), (102, 118), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [13, 14, 15, 26, 27, 29, 29, 30, 30, 31, 31, 37, 39, 42, 43, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 57, 60, 60, 60, 69, 69, 70, 71, 71, 73, 74, 75, 76, 76, 80, 81, 82, 83, 84, 85, 85, 86, 86, 87, 87, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102, 102, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108]
def r2sG : List Nat := [77, 78, 79, 58, 59, 61, 93, 62, 94, 63, 95, 101, 103, 58, 59, 61, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 58, 120, 59, 61, 121, 61, 62, 124, 77, 101, 78, 79, 103, 77, 78, 79, 77, 78, 112, 113, 114, 115, 116, 93, 117, 94, 118, 95, 119, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124, 112, 101, 113, 114, 103, 115, 101, 116, 103, 110, 118, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def mpG : Nat := 0x3fffffffffffffffffffffff
def pool6G : List Nat := [109088670038640, 101530449825357, 98101872184944, 62875843326010, 60607748206653, 101546872093262, 101289224400973, 62875826483261, 95791582242125, 55362654649200, 112525396766821, 59572912812090, 93686612184432, 95859900234341, 112382906688880, 60607749255226, 101413293079408, 78268115611725, 60607750622778, 94790454426480]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 15
  | 6 => 283
  | 7 => 1686
  | 8 => 1154
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4ca7928f1e43cacd6192531ceb635afa8d065cba88f3f0aa427167fa3434839914975dc90ff84528c4177413004dd032be7f51527ecf09613a880f1
  | 6, 0 => 0x3e7ed4783ddbb5d1386e5ce637dbcef53701c3713679b01d3448811933f142853278de12325b0d813153b05530d6b87e2f81e76b2d7d67b82cb880362c81572b2c14dabd2c0753bf2b9892002b64ff7d2b2047a52a9a05232a62669b2832f1a627ecf096270d9af62554cb7b225ba2a721e4c84621b7d7222180e2eb212a0d391e9b32201e08f3a11d960a871d7b666a1c8bfb3f19dadf9317f6bf5a17d2312d16acae3815972d22154f4e4414d9ecbc1486977c14820ea513beb7b6133958aa12b26ad511cc76e7108458330ff8013b0ea342480cf95e9b0aba300a07d06f6d04e3dbd00453b61d0425aabe0415447903f1400c03eb20ac035738af01c6b552
  | 6, 1 => 0x7a26a7b479cd74b1789afcba776cfa4576e0827276b428a275e2df497521280874b0e7c7738fb1e9722a8cbf722445947221037471fb1f467009635a6f6609b36d6e4e016b26237b69a9a0fa645e3a136301649a6236aa0f6227d9f4618753d05fca10c35f93c5ed5f0ad68e5eaa8ee85e0cd01e5d88dc4e5cb52d15594311d4591270ca58239ef358216028562efd6355f1f0d755dc9d4f55cd3b97539006145372f19d5005044c4e3ca28f4db7d3484c1573b74c0a16a64a8180af4a722e714a219f004a194d8848c6844046bd4db7465a3d974525d655442f1a90441ee503432f19564320af3f42f5f389425e03d9415cd873406b17813fdfa3c53f2916b5
  | 6, 2 => 0xb36cc8c7b2d9ff5cb2b3d606b1c02771b169cf96b14341cfb07e5a4dae83a22eae5fdf3aadf4fb33adb74a0bac6ed6afac21df0faafe05e2a8e1d684a84d7033a7f9c59ba69c8c84a5b3b7e7a546bd02a4416bbaa4373566a38b7b3da038174b9fd635639f10b2649e482e759c5d6e6c98e3408d987e3f0b9867a54f982a670a97f504a097382ff3965048c59395579091300a8090c3f5e190952a708e427e658cf978fa8cdb9e198b72df238a0e33218a0d2585895077fe890e09fe872045cd867234da85f73b91858a04ac858214c684f86839836b2d9e83277bba81a0f26e7fc6f6717f1095c87f02a1967df38ad07de191a77d8387f57d5be2df7b5d23ba
  | 6, 3 => 0xec118970e90b07f8e89aeec2e83ddc47e824142ae7ac0757e77c0265e74f12ace704dad0e546c071e508611de507d68be4a5e4b8e40d9db4e3a51e70e3157cc8e0a272b6df483affdf4548b4df1f8fe0df1f1ac5def5daebddfd45f6dd42f536dc243dfed8c531edd782f288d755e02bd6be65e6d690940ed12d4ba0d0c77dcdcfd13b14cec49cddcde12d76cd990ff9cab14746ca59b401c9d24ddcc9439cb4c82b59e2c823f78ec745e04cc6f4f36dc49e95acc405e489c18e893ec164579bc11ed75ac06c80d9c001035dbfad46a4bf557c39be8768fcbdf8c20abc19c9aebb01e2b3babd0068b97b1839b96108cfb91b3adcb917527bb46a95eab4398541
  | 6, 4 => 0xffb3482effb3227aff64e739ff61a1a3fed3f6a6fe80fb11fe369ff9fcc73906fa9a7e07fa416522fa207b27f9d3310ff84976adf5d78a13f4b0ad57f490ecd5f37dade0f3284a41f16a3c92f1614714f1379a86f0fff00ff0395b96ee54ed7fee31b70fedcfceb6ec840100
  | 7, 0 => 0xa6e173a0a373a720a35e04f099bbbfc0975d7d209380fd408ff05a5089a90f10891d3ec085c46f508426d4b0812d5e4080ed28007b3f6a507a961d3077c0398076ca8b5076b6520072f7f9a072b8fbc0710300806eb86ba06e6a5af069a9c1e0693111506702c4b06477c68064302cb0630f1ee062a64c9059368410587632c05576b580538722e0531513304f4d72604d04f7504c8ed3704c274a204597f0c0453a71604359a740409a9b203ec7ec803652a7202d6b59702bf725f02af43b602a8b174028aa17802608f560218019b01d9bbc601c0a2e701b4c169019b0ddb016e377300e3454100bd3370008f734a006f4674006590fa0064240c0013caee
  | 7, 1 => 0x15104eee14e9bf2214c0bcb214be8abf14bc4ede14a27132146ac20b1403919013db80c413d5607813cca60e137d159a134bd769133bc21e12c267c912a4a4ad127d755212373fbc122445001217d218120d0f3e11eb65c011deaa7b1195832f116fd0db11523d8b1105c6a51101aadf10c2f5051090d4931019c3b4101631ce0fef18ff0f544ec70e41ea2f0e204cb00e18e35e0e150fb00dfd8ba00dfabeab0dee612a0dbf61cd0d69f8b30d4662230d3721ed0d1898a10d1410b50cd142340c71dea90c52c6710c51f0e90c1b80000c19d8830bfe21200bda75390bcda6140b5aefaf0b54e87e0b4e86960b4507a70b39e2650b37ca880ae7b09c0a9bb57a
  | 7, 2 => 0x1df8bd821d8d76151d821bb21d4bb7dd1d3c2d0e1cf51ab41ce107711cbc460c1caf01861cadccc41c9097a41c8e841f1c8d0fad1c71e4881c5e9a9f1c463f541c2d7f661c1b4f211bf9dfd31bf5e1041bd09ae21ba7c7c01ba3207c1b41a32a1ae869901abfa9ea1aa030a61a9197481a8af6b41a1ea21819f6988819edad7f19a8d3dc19a37236199cc2f1195f3bea193520121931313f19230430190ee44f19011df918c6294d18c41f831874ded01815c0da17f3691517c4581e17ac9467179f56e0175808f01727759e16d5794f16aee9a8166030cc165ad6cc16550e6415f78b8c15e7beba15e1007b15c9631715670eae1565edc3153e33c3152fb4ee
  | 7, 3 => 0x267858ab26668a43265d76572650a4c8261edfee2604191425efbf8325ba81a225b8ea7e259602d1254d36b0252993fe250cd90024f4c5d324dbb8c024b64aa3249ed5922460f1862457c97323df4b8223dd783523daaaca2378220f231151c22304fb0d2303c0fb22f0ca4522ee679722e906b422bed4602281b2db227764612273fc402271615e226dbbd3224177ba21833ea12161d2ae20fded5320f6840120ef212b20d44a1520ae55402095c482208cfc25208cecac2086e9f02084c1bd2081c225205b4efb201b7f3d2014f6c62007b270200418632003596b1f8a97fe1ec9a6f71ec642f01ec5cdd51ebb6f221ea2837a1e89ccb61e4bb9171e178308
  | 7, 4 => 0x2ed47f692ea2529b2e5e87332e44bd4a2e31d6302e2d98992df7d7e62dcef4e22dcd83092d9f33e42d8fa4172d65b05f2cc663a72caedf972c9b14692c76e7bc2c5edd722c0bc31d2be875e42bc41b672ba3b3492b895bc02b6264c42b57f9062b527f732b4d2cc72b46e2812b1116772aff62512ae907422ada22932aaf75172a9d14172a8e2a132a7f57d22a7cf7832a5c92ff2a23f4e029ffda8d29e3487529872c7129689b07293cc1c1291bb89a2904669e28e7344628ab0abf28a985ec2899f5ac2879f2b528727a442831dca628124cda27c75fc527b0a806278b7ca527805611277ca5ed2757fe68274327e326ff1b6326f90cbb26bde4b62699e792
  | 7, 5 => 0x39b52a9d39a004633969f3d6395d73d239170b0e39023eba38e8d8a338ae67c7386169bc38474df537a6548237235dc336ee023836c2c61036b1bf2b36ae2358367e3a473679b01d3675ac153652973f364a855435e429ae35d2ac59359d6743352a871634cc2cbc34b1ebf2347febe2347ab70e3449c6413406302833b1eab833a2557d335a973e3352c39633472065332c4b1d3315346132f29769328181fc327dfa05325632be3233e70f321b92e7320592b63204fa4d31df1fd531d817e931cb1f323164e7e830f8a76830e943c730e893b330c1874830be63353065364c305d900f2fd2bb572fce003c2fa1bc442f4f3ae72f3605002f2ce4cc2efc0c8a
  | 7, 6 => 0x4281e14a424d1e51422a4e42421ddd714211d02241e127b141dca50e41b2200c416b7ab14128b858411d361940f0e39e40cb0ceb40c821be409b8bc2407c8821406ff8b6406732c94062af31404261af403b100f3ff50f153fe06fdc3f78b50c3f6a99793f61959f3f4cc78b3f0ca2f23f0028873e4b1ee13e43a00d3e02b9c43dfc328b3df1af803dab0aa53da1925e3d6d90453d4862a03d45f12b3cabcc2d3c763adf3c74cccf3c5ebc873c58ab683c4c093c3c26095c3c1464d73bee5ee53bdd40a63bb55a9d3b8dcaae3b8b6a183b801cbc3b56b80b3b41eb9b3b0067963af7f12a3a82c6233a73dc373a268ca03a2551873a12801f3a04e49639cae2fd
  | 7, 7 => 0x4d3320ad4d005ddb4cdeec904cd1460b4cbf4ce24cafc42b4c83a5fa4c7a7c9d4c77ba7f4c5066e54c30b8a94c2d0a244c2707dd4bd606374bcddd2b4ba9c4c84b9e033e4b526d134abd17144aa191504a80de3d4a77870c4a4e736549dd75b74982a83a497785d2496f69e7496638ed495d7fa1493037e2490a59da48eba98648d1af4748c6844048a6f85548a074f0485aadf048471d16483e998a47dec64c47b0c9be47690df2472c79c2472b46ac46da2e1f463a581f4634331745d18b1345ccf0244598f8e745553f88453e4e04452fd3f845282aa744f1f74244b4b444446036eb444e344d4424224d438a343e4361a93f434e2aa4428ebcaa428bfec1
  | 7, 8 => 0x569c25a256650c99563011c75627727b55e8acb955e5f96d55d15a345596417f556ef3b355699f64554a45ff55440f9955303493550f262354ff352254c5c3a15477ee8d5476faa35462dc165430fa395428944e5410e65d5403f6e653fe502253f1ac0b53e2c52953ba0d8353b74a9a53a43993538940e0538401d153404fd452effc0552e892b352bede4352868432527c3460522f72ed522a682e51bceae651920652516870d5512140b0510786b550ffbcde50bcc399502391ce50163bdf500991ba5006373e4fe997fa4fd735c54fd24aa64f3dc68f4f2f8ef04edfaee24e92fb404e67cd534e5dbd5f4e50438c4e04f6154deb8f024d5727714d34ddb0
  | 7, 9 => 0x60ad96c660927ba8601628c4600d8e465fe8db155fd157055f932d325f722f0b5f57bf115ef28c9d5e91c3d35e87656b5e7a70745e21f32a5e0501665dfd2e695dfc1d035dd1ec855d81b6995d5527af5d448e255d2039a05cb9cc0e5ca815a85c8581a55c6f7e7f5c6f06355c5f392f5c539b3d5c09abb45bf9ce315bf685265bc1c96e5baf4fea5ba8fc525ba47d135b72c7095b5bdba75b2f385c5ae670115ae63bb05aa98e8b5a659f515a3f1ea55a25d20559c7dc1a59b96e7758ee558458c9fb5958b6388d5801c42a57fe302e57efe95c57cf97e557ccd25a57b392b157896fd0578368f4577cac4657105f8757070c4f5701c2f056b5173b56b3e7e0
  | 7, 10 => 0x6b34f9f16b181bb96b12ba756af397156ac05b686a7ae5b86a5d6d8d6a31dc946a09992e69d17f0b699823836989a0f669840b4f69374aad68f7627768e6710468e44eaa68cf74db68afb5526884795d6880bd9d681828b06810395f67f50e0767d9a4b667a36444679e9220679d2e7c67959c436782860067827809676af8876694eb3d6604f7c465f834e665cbd25865a3f96a65a07173657a267a6566451d64e7d4c564e4a61b647e4f7463e5275863d7187c62e9a1cf62d1bbfe62ba71b16279d8166268a4d7625000bf6236c44d621c3cdc6213a720620d2f93620cfb8261e2c01a61d13c4461c56d4a61c4ca09614187b8610723526105ed1760da198d
  | 7, 11 => 0x75fe789e75d861e675b65fd375ae762f7570a5497567283f7550630f750cc31e74ae44da746f70fc73ed845973b93c3b73a42ebe73560f767321822a7318b350730cbc51725cb80172311bb1720425c371f9328571a14ffc7199e6aa716ac3be715ac77b70ff8aad70f0696570e2a20970abd6ca709007b3708c04e070509656703d20ac6f4173fa6f0d31046ed9ebf36ed76ed46eb3f09e6e93a4626e8d91ff6e7d88a06e7d7d3d6e7094f26e6c0d696e6463096e295eb96def1a866dee6d9f6de910696dd475796dc9ac696da50fba6d856e2d6d49040e6d38acc36d0372a86cfe579d6cf2dada6cf2899a6c3955c36bdbbe3f6bc734426bbee3576b7f01cc
  | 7, 12 => 0x80980f6f808509f280761e00806c4422805e5dea804fcc117fefb15a7fd7b1b17f7740317f0d5c5f7ebd748f7e61588b7e36f1407e1641fe7e09bf007e0913087d7f39fa7d58310d7d475ee27d2177ed7d17b4527cea26557c674eb07c64985d7c5a822b7bf5e21c7be6b32d7bc7bc8f7b92d5907b6994847b621a007b4e07a07b2246947b205a2c7b1c5cd87ad3412c7ad2aeaa7aad0ea97a9af9cf7a94adbc7a901d957a6026a379fca58d79f31e1879a807f879945916793b1da0792b006d7907e91678975718786ac26e785591a877d0a06477919002776d562d775bdef57713c9a176f2570576d780d6769aab27768628ac7680540a76547652760eb67b
  | 7, 13 => 0x890870db88f3d1a288dc4f8288db1f0e88d88a2d88bb8eed888c16d2884a06e78822531b880cee8687ef607b87e6404787b6a594875bae16871ac8c186e9adc286e0833686a83d238698f625868e90528645f25585d766e985b1dc568592eb8c857a9b8085325e8685070f148496e31e848f9194847892e4845ae46884554d6184518e92843d8d4b8429fe2384219e82841c76e084068842840254fe83ff176483e2b03383d8973a83d55b4e83bdb7d783b3d10983b1fbbd83af9dc38395fa128389776d8369a5838338b34d83277bba83134f6282af60f1826b17d78266625e82649a20822613d18215a08081f99a16819191418159c9f0811dfcd680b06233
  | 7, 14 => 0x93d1fa3b93c53f1393b4f316937bc7e49347b7de9334d6a1933492f792cbdb9a928f37499282103691d10b0191b43b4191945fd99172b7249148ac6d913362cd9113a2ba90faa97290e37b6190c20f4b9079741d9021a2cd901c17b58ff2cada8ff1716e8f4736618f43dacb8f212ce38f156fc48ed7b53c8eced4328e51afca8e4a8ecf8e441ff08e1d882c8e112fb38df3f5888df2c8258de4625f8da15e9c8d4c72af8d44168d8d3ef1a38d38fc838d32f1478d1a424e8cf93f138cd964bb8c3351a28c1bf0918bd8affb8bd3b9018bbf66068bb7d2648b74f7bb8b313f378abe55c88a89fb078a0e8f9289fc154189c1a697899abba3898c180c896d434e
  | 7, 15 => 0x9d65f69e9d1992669d0e6ffe9d020e569cf576d99cbee8b19ca0039b9c9face29c9763979c797e4c9c76cb349c54ffba9c542b6c9c16ef6f9bdb3efb9bc412cd9bab27c59b69b2ca9b0e5f319b02a3d69afff3be9abd2e659a9a9c9d9a8db0ae9a63a1d99a5d01ff9a5a1d339a552cae9a53094c9a1ae87b9a03286599d39a8b99a96ef699a7df6a999572f6998ff080993a63059939ddbc992f409d99283a1e9886f9ef97e4afb797be88cd97bb0c79979656a297457b0a9716b44a97079ec697047a5c96ec295d966ae86f9661c83b965ef87c965daa8995d7360a95ac9039958b1c4595738f3a955296eb94b35c5a9444c59393ff3e4593dbdd1893da54a1
  | 7, 16 => 0xa89574a1a872fa8ea7df69cca7a52599a6c8dad4a6b97dbba699e0a7a6971700a669eeeca6292400a6226416a5fa450da5ecd2b1a5df2d46a5b70c88a5800250a546bd02a4e06358a4d55030a4cde5cda4bc5e18a4b7ded9a4a9a228a476667ba454e127a3e7e7a7a37e4e9ca3120dc9a30fcefea2d4b0bba2d128c4a2cdcad7a2c6791ca2c04d87a20951b7a1f7d8dba1f31067a1dd5d1fa1c4a359a1bba7cca147638ea143cb06a13bc272a133486ea1237ddaa0c97d86a0c6f477a0801229a0761805a01091ea9fb7055e9f73db939f365de99f0120089ef5815a9e9ddfd89e94a6369e7e74ea9e7b9da39e57715f9e17c8699dede79d9dbfc3e49db3b2ca
  | 7, 17 => 0xb1a7239cb17be717b1698887b12b8a76b11e3baab0b93c27b07e5a4db06b73f1b05be5f4b0545d2cb050b63ab03607c1b0121dedaff6235bafc067caafa095e0af7c2f46af4ca8e9af31cc0faf2ac814af071ab3aec2a81daec08c48aea20834ae500f21ae322b3fadf88a58adcf8617adc0bf04adbefb81ad89a750ad5428b2ad3a037dacf8b329acf8891eacc4bd5cac9d4b7eac65e7a8ac5d950eac5bd2c7ac52b293ac523555ac20b071ac16f3faab951a5aab8d39dcab392a54ab2b35feaafa63baaa98ad1caa7b104aaa5056b2aa1d5a1ca9fd05ada9e6cc51a9c9db72a9c9ca00a9be5ca7a9979555a93d9ef2a93b4b2ca92d2baba92d13a9a920f00c
  | 7, 18 => 0xbd1d9028bd18fb95bcf52ed7bcaeb2babc7535f8bc53f60abc440992bbe8538dbbc864ccbb8b5491bb70eca8bb623642bb3418a8bb0557aabad91d02bace1b3bba7e2584b94fde4eb94cd0e8b9375b9fb90213d8b9012b50b8c36772b89a4bd5b894ad2bb85cbcd7b84bc6d0b846c6edb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb754e947b72d5cdeb710088cb7006928b6b87180b678c9cab62bb33ab6149251b5f12616b5efae6cb5a4d64fb5a419bfb59fa9bab58526fbb57b861fb55bb435b5582c3eb45d2689b4398541b40f1e9bb4098ec8b3839ff3b35beb4cb2df2d80b2de4f3db2cbb00fb2b0923cb2a1d77eb2754e97b2115aa0b1df68cb
  | 7, 19 => 0xc7d6f5bac7846e85c75b8179c72e71cbc6f4f36dc67ed741c66834e2c639282cc627700cc61e73d1c5c6048cc5bcce23c5bbbe75c5afee9bc59b4121c577fa23c56630fac55a2346c544ca0dc5321e52c53154c8c506b13dc47e605ac45af3f8c41ba014c3a53f24c3569fdbc3455f8dc33e8f23c331fdcfc2dfd697c2931cfdc25b691bc24e5a2fc1ef4465c1e6d52bc1a85d2dc19d24fac18604b2c16ce0f6c1609695c15ab574c1232ffec0c99b53c0b3447cc07bc497c05e4836c047c27ebffe1095bf9b2b24bf96f89dbf83f7c1bf7ad17dbf16cc31bec32b5fbeb6a4dfbeb18fb5be47c04fbe3befbebe16caf7bda6d551bd816734bd67066dbd2f0daf
  | 7, 20 => 0xd1eeb3c6d1d9204fd1a91410d1a448b6d1817556d17678aed1516c83d14c61b5d130158dd0f9b3c2d0e5aa67d0ca075ad0aaf3fad0a2f2ecd06dac55d02833bacff4336ccfd9e847cfb91ec9cf1008b0cf007eb0cefcf6b9ceeac8afce860bb7ce2a00c4ce143b7dcde4a846cd97494dcd938fb9cd88a925cd886acdcd679067cd3d5fe9cd2dcdf1ccfe52ceccf20270ccb0237dcc88d239cc6e1a3acc6544b9cc478247cc057ca9cbedf5bbcbd7efcecb82671bcb8040fecb761153cb214f4fcb03894ccab28e00ca700344c9f1106cc9d6be69c9b46058c952a32ec945605bc92ddc4bc909674cc8f9ad78c8c84686c871f6cbc8677298c861f688c80901c9
  | 7, 21 => 0xda208f12da0c126ed9ec8cf9d9cd7083d9c529f5d9b4fd8bd969bdaed95c77e4d92f797bd92e15f4d917b965d8c49050d8c02ba6d8b3a6c1d8ab8c6dd843d19dd7e235f8d7c0e84fd7b888aed79fc674d755e02bd74b9fccd739dc77d72631afd7081d77d6cf9d79d6cee20ad6b81969d69fc53ad64c5e49d633f60ad63069a2d600ba5dd5fe0f03d5b26c0fd5723b89d56132d8d4fca1f7d4e71ac7d4c61c2dd4b8aee9d4a27a0dd46da0e1d43ee6d4d4385617d42cda16d40d082cd409145fd3e51f19d3ce8abdd39c51fed39c40ead3984e2ad37dfa44d345fb93d30e7a80d2ff4059d2f4a8c9d2f06e18d2bbd396d275bea4d2619864d234f3ead202a09c
  | 7, 22 => 0xe1ed1569e1e899f6e1db0a1ce1da975ce16874dae14cbadce13de105e123dac1e0f8803fe07ee5e7e045310ae02ea024e01c9ac7e01b008cdfc005fcdf7e4a35df6f9a27df565032df4ebc90df358e02df0e1470deea97d0dedfcd84de83f0e0de6f68a2de6cf44bde5662c5de50faa1de096a95ddf1c139dda7b50cdd749ccbdd4a099fdd455094dd1950dedd191330dd12088cdcd3cf97dca588b8dc9f5b07dc8abbcedc8733d7dc826413dc3e8f5edc31a644dc2300fedc198727dc185a64dc0b7ceedbef145fdbbbd8b2dbb49797dba99926db9571fcdb8b9fa6db8828b0db57c61adb5596eadb45133bdb2d59dedb2c0f0edaf1cd85dae8fa02da706628
  | 7, 23 => 0xea29406fea0e9b62ea03d252e9e44460e9d2a346e95de944e9220671e8d49d57e8bdf12de8b96856e8881260e83f33b2e824142ae7e61875e7e545a2e7e1bd1ee7ab016fe7962871e7934159e7889a4fe776ca17e74bdd42e73c13c8e6e9c486e69c1567e668c321e651a75de616bed8e603d098e5d3c32de5d309aae5d2496ce5cf83e1e5abbc3ae5717096e54b256de542d710e52a800ee4d7559fe4cb9d88e4c4065ce4b06ecde485ba91e47c4251e43165f4e42e6a2ae42b306ce42b15fce3fe676ce3f6a68ee3db78dee3d9d697e3d75465e3aa4360e36d6b55e36cade1e3592ad3e353018ae2f3e19fe2e37376e2e25028e2a5312be24d3f82e2269ec9
  | 7, 24 => 0xf2536c16f25056e8f2366f09f1ee5b8bf1e89c18f1cc1a80f19ff405f19517eaf16413b5f15d236df0f98832f0e6f45bf0e367f1f0ca90eaf0c94cbff0b3f493f0af8180f0a226bdf09c7637f08555aff05a6807f05630cdf008d9a9f007c874eff34a12ef68ee2cef1f004ceefdf988eec719adee9f484bee936416ee84adb0ee694049ee6744aaee5c41c7ee587d50ee0f2c2aedd4fa86edb1d2a7ed9e5d65ed8889f2ed853575ece180a5ec953893ec1a5c24ebea2dceebd3af4deba35667eb7388ebeb50b2f4eb477ce2eb31f22aeb1ba777eb1411dceaf3ab7dead474f3ead446bdeab89a10ea9f905bea9e88f2ea86bbddea5ac554ea4dbb54ea2a57a9
  | 7, 25 => 0xfb9fd784fb804d2bfb7b65c8fb763187fb44f4a7fb3c0fc5fb10c087faa06856fa98be21fa6d2ca9fa6b5027fa19b46bfa0eb0fff9deadd5f9573119f95093e6f926833ff905cab7f8d8aad7f8c94348f8b68fc1f893c2a6f87c35dcf85ab196f85763bff8534844f8458c3cf81cba4ef7bb82e7f7aedcd5f7ae3510f7a652a3f77e567bf77d9447f771dbe4f766e720f75ce064f727ae49f6be1b59f6b7773af687e403f6819ca5f5ef30d3f5c9ffdaf574474bf55246cef5353541f5240c81f4eb92e3f4dc82a0f4b52652f4a87c20f494a606f48dc47df47418e3f43500daf4328f65f42db7bff417d57ff3e928d1f35e7998f2967310f2801299f264f621
  | 7, 26 => 0xffef333fffd52eb8ff9991a6ff72d936ff27f417fee7a18bfed5ea95fed01455fec60661fe9888c1fe4df67ffe3e28e3fd9c6aa0fd3b8b21fcb7da38fcb043e9fc792c06fc6f4d12fc5978d2fc3b89e7fc304385fbb3eaef
  | 8, 0 => 0xe5d0d590e0815b50dcb36fc0dadfa5a0d82bce40d7d6c860d3268a60c96cc030c7ea7a60c773f860c5d09e50c51f0e90c3965cf0bfe0a830bec28f30b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09bf261d09b19a3509362f25090539cd08f35af207db97c807c4f17b078c2302074f5184072f7f9a072b4421069910f8068a02260630f1ee05dedabf05576b580542e9eb04c0635404782a160449746d03ec7ec803b7b653039fa6b50335e21d030b9f2e02c61e3b029f3d030223e0970207384501dbcf08012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1d6cc1251d4bb7dd1d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071baa89ce1b7a5e6c1b5837d81b23c1681afe2ed51acd78dd1ac0a6871a8a871e1a69146e1a512f1a19d9378519cec22119adf713194af0fa191da05119056fde18d249fc17beeb92179e9253168f19c1165c071915ecdf7b15c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b9b2991398ef501383d228137f559c13741cbf136e7e03133beb4813172ba712afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f597a970f3ad1d20f0eb80d0ebf3942
  | 8, 2 => 0x2b0034712adb030f2a92cbe42a7f57d22a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2946da27292cd5a028e43b1e28d33cda28ca801e28c93b4a27b71d742770017726c984a326bddde32651bd62263c19f42629e4ba2617efd52603f20d25b8ea7e258b0893254a64ef25050bbd24bbdf5924582c842406283b23d66c0123d4433c23c8f7f1237cdf7523771c9922a83ace227957f7224ab559224177ba2192b39b21746136216a7a5e211ed87820fe59dd20e76f1520d53b2f20d44a15209f6777207f55312073dbac20413c611f6c42e51f598dcd1f54e0291f3737ef1f233dd11f1de2f31ec5cdd51e6c691a1dedaf2f
  | 8, 3 => 0x3958a0f3394fb8b4392c4c5d38e1339038b59803379bce5137839df33758d8c136c21e2336b8da2f36703f8936650291360b263135d682b235c8138a351f28e7351a71ab3517af4534fa3e9534f241283415ef49340a2dc333fa8a6f33c6600133b1eab83380ffa732f7a62632d3b4783281b02f326090e23242a89b321af59831e4c1ee31caa44b31a90883316461b03157935130f8a76830ef0df930be633530a6a31f2fd2bb572f636d592f407caf2f2d3de32efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d8fa4172d85324f2d0125432c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd485
  | 8, 4 => 0x4719203d46f7d7e6467d24f3466ebc01465f8381462e36a1460f7327455186bb454ab35b451c491b44fac76444a1f9124464ac9d4424224d43ef3faf4328eb01431145a443007ac442a966054273a13c426ce242423154884210a9cf41dca50e41bedf3841a8ab9b41a5e610416b83fa41579f7d4129e34b40fbaa5140bb7374404f1c0b404bf199403b100f3ff68f7c3f6bf1183f3c68383f236fb03ea9d6383e95daab3e8e344a3e70b6583dd5d1c13d5b38783d421e443ceb48163cd658e83c82caf53c5a87423c5548163c1a0eb13bef7fd43b7a38d33b6409d33ac240543ab903833a93fdb63a5d6d8d3a4da21a3a4adc8f39def1f939b588833969f3d6
  | 8, 5 => 0x57fe302e57897d185709eed65701c2f056f6dacc56cab36256bc14ea5627727b55b0691a555817c954faa4b654b439e8547a381d53af9a6d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab518776db5169f3c25146eedb4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ecd20774ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c3413564c197ce34beff0934b8bd0864b7de2204a46c8134a3e12424982a83a4979bcf2497785d24942a334490f85aa48c49ed04881287348729a87485d335648262bfc47fcc98a47aa8650479eb2bf475dbbe84747e7a847311ff74729fcca
  | 8, 6 => 0x653f8376650d0185648b31c7640b0b2163edca6b63e0daa3637cf86f632cf89862e4a8246256236e62407f8b623d59bb61c4ca0961aab76f619d587e61705634615fcb7161437d3a611f4c9560de9ed7606bdc576067bfc35ffebdc45fe8db155fd157055faa0f485f42f66a5f0aed525f0070025efc72495ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c83f2055c5f392f5c4f4d0e5c09abb45b642e405b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f515a3189ca5a079d6d5a07587a58d9d41758afec955843cc14582c6ced
  | 8, 7 => 0x716e180b712eded37124643070c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fe72bac6fe334a96fbcfbd86efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66e6463096def1a866dedef186ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bd100ab6ba28d866b6945db6aad1ab56aa6156169a020e9699823836992b6f76990f250698745fb696c7d4d6905f1de68cac957689a8b93686b79bd67fd978d67c38335679d2e7c670c27f966a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1
  | 8, 8 => 0x7cd1c3137c6652a27c5b23ec7c5139427c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4dbe1a7a4a86af79fca58d79eed83c79eac4a479e4cdcf796de2c779413ee278bbf1df789c2ad678684b4e781bbe88781b5a2d77eaa2287761408c775fe21d7703944876f5200b7656ba3b7610422375c248c775ae762f75a33844757c98e9757993917546e97a7506df3b75001a6b749a9120744b2fc67433b9e77432ac4a74211ddd73f2d57473ed845973d6544573c806ee739aba4d72f0848b72973ea3723112c2722f1a6071ed8a39
  | 8, 9 => 0x8af104c38ad60a1f8abc432d8a80765f8a59084f8a31c07589b41fc0897f98c8896c6154891d8b73890870db88f3d1a288d9bf08888c16d2887fc3178836d17687eccaff87d44ae6878f7c00873abcfc873a781286b3f4e8869920c38679d8ee863e8dca85e9baae85a5fba685618e7785096e7584a4eb09848e733984833e2e84554d618429fe238379858d8338b34d8335bccb8315e72a82af41db82912c538245fc6c81a96b4a81825f16817d0fd48160916380f8674380bf2f2980761e00805cdfa18059a252800163fe7fdacc907fd0a08c7f4e6f717f3218677f07cb617eb1fcf27e7070f57e66cd0b7e439ce07e29b6107e29734e7ddf8e827dbe6738
  | 8, 10 => 0x99601a5b99563c299953801d98a02c33988a940b9856c76d980b978697f29c19973ed5bb971b78fa971576b397079ec696bfd52d96135d6e95f6170295beaa3695b644f0958b1c459575775e94ba15be942285489403e07a93ef512a93b4f316936e5d7d92e0a5cc92b76c1d92962d02925f47ca924c0e4492271bc392251e76920fb90a91b43b41916cbbed913ca0a890f3b9b090bff9e990bdf75290bb5efa904481bd9016997d8fd5b8278faf63b68f7e85b78ebfc4d98e51afca8e2d228d8d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518ca08ee28c39ef2c8bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b313f378af95f2b
  | 8, 11 => 0xa850758ba8249728a7d6ccb2a7b45779a7a52599a787170ba7451c10a7325707a6ccf1cda6c36e48a69ea38aa641cd3da6132c8fa609bc34a5e1048ba5b90342a5979a20a595d4a4a54897d8a4c3c76aa4bc5e18a4219285a3bc95ada2dc573ea2856c09a22ad984a1f93924a1dd5d1fa1798e48a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f7083209f665d639ed6f20d9eb37de09e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f
  | 8, 12 => 0xb5f3d32ab54ee1f2b5416367b4bc9425b428e0a8b3a73663b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2fc440cb2eae545b2840b19b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb07786a3afe6373aafb0ccd5af22ab5caf18598aaedf1bd4aed3962eae42d19aae13f666ae04ca34adeac070adb40031ada8e087ad59fbe6ad3efc7bacf8891eacd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abd6dc81aba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab346810ab24231eaae93829aaab0016aa913bfaaa8f5ebaaa83b7faa9dcb0daa920f00ca9167427a8b166afa8a06769a87d0737a854886d
  | 8, 13 => 0xc397e1d1c397ce49c35c2706c33e8f23c31a71ffc2f82f95c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1666d39c1162fb5c0b1d38bc05ae385c01f313fbffa6377bf6310eabf4b6b8dbf344d4bbf043721be91cc00be9151c1be46a967be447e4cbe3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb5aa7dabaf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0ff7aaba0fad65b97c442db94a71c2b917cd8fb91526ddb8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b6074455
  | 8, 14 => 0xd258d557d2239776d220727dd2093797d18f0176d170931fd134612bd0cad57cd0ca075ad0c5d5bfd0a58c92d0a04b2ccfe6e6c3cf7e006acf2bfc21ceeac8afcee4c0d7ceb0de56ce88a557cdfdc547cd75390ecd3d5fe9ccf611f9ccc2315bccaea0ebcbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcacc134fcaada87dcaa8a944ca6f605dca61dc07ca247a61c9c5b1c5c99f71c2c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec88e04d1c8056c20c78ef939c74fc98cc749d4ecc6ac745fc665ab70c65c11b6c5d12534c5abd77cc5abd254c57e8c6bc577fa23c56e85b2c4fea445c4c3a943c4724e40c401c7bcc3cac511c3c94e1e
  | 8, 15 => 0xdff6d8e6dfdc66f4df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db9571fcdb22e5a3db1f1e4fdb1011a3dac79d07da67937eda3e4308da3bba91d980a4dad965f631d92f797bd909a4cbd8d3cd99d8bf007fd8a058a1d88972f7d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5f04245d5a17579d57b2f68d5785759d56e1b5dd54d50f2d513ef94d4f48d21d4e71ac7d4a70246d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd292fa8e
  | 8, 16 => 0xef602a22ef56e089ef463ff4ee9ef714ee936416ee43f5cfedaebc5ded4cb68cec49cb77ec02065cebd3af4deb9a0147eb6e52dfeb693e5beb5d2db6eada512aea5ac554e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae8b74285e815afe5e7b46f4be7ab016fe7a23e5ee7919837e7484ecae6e03b4ae6c9add1e6b6c017e646e807e60659a2e5e6e061e5d309aae5ccdce0e5b9d19ce5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e24d3f82e1daa23be1b418c1e18cd7c5e17f6a1ee145aa89e11b01c6e079795be052c65fe02ff8c6e01b008cdffc3c88
  | 8, 17 => 0xff1600c5fea82cddfe9888c1fe4a5a22fe2600bafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fcd07d12fc959272fc6f4d12fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfa3b72c5fa15893bf9305a69f886cad6f8213c27f7e6f7f4f7cf37def7965a78f7705476f6ba45b7f6b1a46cf65a6128f5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f4a27137f43ab31cf42ebc7ef412b20ef3f7ad9df2d80fa1f2d2750bf2cdd8a2f29d48ebf2721ab8f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436ceefced22eef8f5aa1
  | 8, 18 => 0xff42f187ff27f417
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe01b008cdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ec00ec00ec00ec00ec00ec00ec00ec00f000f000f000f000f000f000f000f000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000eca0eca0eca0eca0eca0eca0eca0eca0e000e000e000e000e000e000e000e000ffffffffffffffff0000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc00aaaaaaaaaa00aa00aa00aa00aa00aa000000000000000000fffffffffffffffffc00fc00fc00fc00fc00fc00fc00fc00e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0135f135f135f135f135f135f135f135fffffa0a000000000ffffa0a000000000ffffaaaa00000000ffffaaaa00000000
  | 0, 2 => 0xffffffff00000000000000000000000000000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff0fff0fff0fff0fff0fff0fff0fff0ffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f000f000f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff000000000000ffff000000000000
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f000f000f0f0f0f0f000f00033333333333333333333333333333333cc33cc33cc33cc33cc33cc33cc33cc33a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xff00ffffffffffffffffffff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000ffffffff00000000ff00ff000000000055555555555555555555555555555555ff00ff00ff00ff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 5 => 0xff00ff00f000f000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000fff0fff0ff00ff00fff0fff0ff00ff00a0a0a0a0a000a000a0a0a0a0a000a000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00ffffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ececececececececececececececececeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffaaffaaff00ff00ff00ff00ff00ff00cccccccccccccccccccccccc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 7 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0fffff0f000000000fffff0f000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffff00ff000000000000000000ff00ff00f000f000ff00ff00f000f00000000000ffffffffffffffffffffffffccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 8 => 0xff00ff00ff00ff00ff00000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a50f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ff00f000f000f000ff00f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00ff00ff0000000000ff00ff0000000000cccccccccccccccccccc0000cccc0000
  | 0, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000fffff0f0f0f0f0f00000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000ffffeeaaeeaaeeaaeeaaeca0eca0eca0eca0ffffa0a0ffffa0a0ffffa0a0ffffa0a0aa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 10 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffff0000ff000000ffff0000ff000000aa00aa00aa00aa00aa00aa00aa00aa0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccc00cc00cc00cc00cccccccccc00cc00cccccccccc00cc00
  | 0, 11 => 0xfffffffff000f000000000000000000088888888888888888888888888888888aaaaaaaa55555555aaaaaaaa55555555cc88cc88cc88cc88cc88cc88cc88cc8800000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a813ff13ff13ff13ff13ff13ff13ff13ff
  | 0, 12 => 0xf0a0f0a0f000f000f0a0f0a0f000f000ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f000000000ffffffff00000000ffffffff0000ffffffffff00ff00ff00ff00ff00ff000000ffffffffffff0000ffffffffffffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffffffffffffcccccccccccccccc
  | 0, 13 => 0x1f5f1f5f1f5f1f5f1f5f1f5f1f5f1f5faaaaaaaa00000000aaaaaaaa00000000fffff0f0fffff0f00000000000000000ffff0000ffff0000ff000000ff00000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffff00000000ff00000000000000
  | 0, 14 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffff000000000000ff00000000000000ffffffffffffff000000000000000000ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f0000000000000f000f000f000f000ff00ff00ff00ff00
  | 0, 15 => 0xfa00fa00fa00fa00fa00fa00fa00fa00cc80cc80cc80cc80cc80cc80cc80cc8000ff00ff00ff00ff00ff00ffffffffffecececa0ecececa0ecececa0ecececa0aaaaaaaaa000a000aaaaaaaaa000a0000f0f0f0f0fff0fff0f0f0f0f0fff0fffaaaaaaaaaa00aa00aaaaaaaa00000000c0c0c0c0c0c0c0c0cccccccccccccccc
  | 1, 0 => 0xffffffff00000000f0f0f0f000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa8888888888888888cccc8888cccc8888cccc8888cccc8888
  | 1, 1 => 0xffff0000ffff0000ffff0000ffff00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00cccccccc33333333cccccccc3333333399999999999999999999999999999999f0f0f0f0f0f0f000f0f0f0f0f0f0f0005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaa0aaa0aa00aa00aaa0aaa0aa00aa00ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 2 => 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffff0000000000000000ffffffffffffffffffffffffcc00cc00cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f0f0f0f0f0f000f000f000f000fff0fff000000000fff0fff000000000
  | 1, 3 => 0xffaaffaaffaaffaaffaaffaaffaaffaa00ff00ff00ff00ffffffffffffffffff33ff33ff33ff33ff33ff33ff33ff33ff5555555555ff55ff5555555555ff55ff00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffccccc0c0ccccc0c0ccccc0c0ccccc0c00f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 4 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeacc00cc00cc00cc00cc00cc0000000000aaaa5555aaaa5555aaaa5555aaaa5555f0f0f0f0f000f000f0f0f0f000000000eca8eca8eca8eca8eca8eca8eca8eca80000ffff0000ffffffff0000ffff0000
  | 1, 5 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a011ff11ff11ff11ff11ff11ff11ff11ffffffffffff00ff00ffffffffff00ff00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffff0000cccc0000ffff000000000000
  | 1, 6 => 0xafaaafaaafaaafaaafaaafaaafaaafaa0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fafafafafafafafafafafafafafafafaf13131313131313131313131313131313ffff0000ffffffffffff0000ffffffff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff0033003300330033003300330033003300
  | 1, 7 => 0xcccc0000cccc0000cccc0000cccc0000fffffffff0f0f0f0fffffffff0f0f0f0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccffccffccffccffccffcccccc00cccccc00cccccc00cccccc00ffffffaaffffffaa0000000000000000
  | 1, 8 => 0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555ccccccccccccccccccccccccffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 9 => 0xfffff0f0fffff0f0fffff0f0fffff0f0eeee0000eeee0000eeee0000eeee0000cccccccceeeeeeeecccccccceeeeeeeef0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffff0000ff00ffffffff0000ff000f0f0f0f0f0f0f0fffffffffffffffffaaaa000000000000aaaa000000000000fffffffff000f000fffffffff000f000
  | 1, 10 => 0xf000f000f000f000f000f000f000f0000000000aaaaaaaa00000000aaaaaaaaffff0000aaaa0000ffff0000aaaa0000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a00000ffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000ffff0000f0000000ffff0000f0000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 1, 11 => 0xcccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0000000000000f0f0000000000000ffff0000ffffff00ffff0000ffffff00f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 1, 12 => 0xfffff0f0ffff0000fffff0f0ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fccccffffccccffffccccffffccccffff
  | 1, 13 => 0xf0f0f000f0f0f000f0f0f000f0f0f000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00fffffff000f000f000f0000000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 14 => 0xffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa0000aaaaaaaa0000000000000000000000000000000000000000fffffffff0f0f0f0ffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00ffffff0000cccc0000ffff0000cccc0000ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 15 => 0xcc00c000cc00c000cc00c000cc00c000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffffffffffffffff0f00000f0f00000f0f0f0f0f0f0f0f0a000a000a000a000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ccfcccfcccfcccfcccfcccfcccfcccfc
  | 2, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000afafaaaaafafaaaaafafaaaaafafaaaafafafafa00000000fafafafa00000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffff00ff00ffffffff00000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 2, 1 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fcfcfcfcfcfcfcfcfcccccccccccccccc0000ffff0000ff000000ffff0000ff00f000f0f0f000f0f0f000f0f0f000f0f0ffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505
  | 2, 2 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a000a000a000a000ffff0000ffff0000fff00000fff00000ffffffff0f0f0f0fffffffff0f0f0f0fffffffffffffffffff000000ff00000033333030333330303333303033333030eeeeeeeeeeeeeeeeccccccccccccccccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 2, 3 => 0xfffffffffafafafa0000000000000000f0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111155555555505050505555555550505050ffffffff00000000cccccccc00000000fe00fe00fe00fe00fe00fe00fe00fe000f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 4 => 0xff00000000000000ff00000000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaa1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00aa00aa00aa00aa00aa00aa00aa00aa50505050505050505050505050505050ffffffffffff0000ffffffffffff0000000000000000000000ff00ff00ff00ff
  | 2, 5 => 0xee00ee00ee00ee00cc00cc00cc00cc00fffff0f0fffff0f0ffff0000ffff000011551155115511551155115511551155555555555555555555005500550055005555555555005500555555555500550000000000ffffffff0000ffffffffffff00005555000055550000555500005555ffffff00ff00ff00ffffff00ff00ff00
  | 2, 6 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccfffffffff0f000000000ffff00000000000011111111111111113333333333333333a0a0a0a0a0a0a0a0a0a00000a0a00000eecceecceecceecceecceecceecceecc
  | 2, 7 => 0xff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc0000ff00f000ff00f000ff00f000ff00f0e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0
  | 2, 8 => 0xff00ff0000000000ff00ffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000ffff0000ffff0f0fffff0000ffff0f0fffffaaaaaaaaaaaaaaaaaaaaaaaaaaaacccceeeecccceeeecccceeeecccceeeef1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1
  | 2, 9 => 0x5555555555555555ffffffffffaaffaa0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcf00000000ffff000000000000ffff0000
  | 2, 10 => 0xffffffff00000000fffffffffffffffffffffff000000000fffffff000000000ffffffffffffff00ffffffffffffff00ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffff00ff00000000ffff00ff00000000ffffffff0000ffffffffffff0000ffffccccccccccffccffccccccccccffccff
  | 2, 11 => 0xffff0000a0a00000ffff0000a0a00000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaafffffffff0f00000fffffffff0f0000000000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 12 => 0xccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300ffff000000000000ffff0000ffff000000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00fc00fc00ff00ff00fc00fc00
  | 2, 13 => 0xff00ff00ff00ff00ee00ee00ee00ee00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eeeeeeeeeeeeeeee000000000000000000000000000000003333333333333333cccccccccccccccc0000000000000000ffff0000cc000000ffff0000cc000000ffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaa
  | 2, 14 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffffccccffffccccffffccccffffccccf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0cc00cccccc00cccccc00cccccc00ccccffffeeeeffffeeee0000000000000000ffffffffeeeeeeee0000000000000000
  | 2, 15 => 0xcc00cc00cccccccccc00cc00ccccccccff11ff11ff11ff11ff11ff11ff11ff11fafafafafafafafa00000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffaaffaaff00ff00ffaaffaaff00ff00ff00ff00ffffffffff00ff00ffffffff
  | 3, 0 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000f0a0f0a0f0a0f0a0f000f000f000f000ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 3, 1 => 0xccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffffeeaaeeaaeeaaeeaacc00cc00cc00cc00aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000fffffffffffff000fffff000fffff000fffff000
  | 3, 2 => 0xf0f00000f0f00000f0f00000f0ff0f0f0f00000000000000000000000000000ffff3333ffff0000ffff3333ffff0f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 3, 3 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f0ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffccccccccccccffffcccccccccccc
  | 3, 4 => 0xcccccccccccccccccccc000000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000fafafafafafafafaaaaaaaaaaaaaaaaaffff0000ffff3333ffff0000ffff3333ff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00ffff0000fffff0f0ffff0000fffff0f0
  | 3, 5 => 0xffffffffffffffffa0a0a0a0a0a0a0a0fafafafafafafafafafafafafafafafaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff0fff0fff0fff0fff00ff00ff00ff000000ffff0000aaaa0000ffff0000aaaaffff0000c0c00000ffff0000c0c00000fffffffffffffffff000f000f000f000
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffffffff0000ffff0000ffff000000000000f0f0f0f000000000f0f0f0f033223322332233223322332233223322cc00cc00cc00cc00cc000000cc000000f0fff0f0f0fff0f0f0fff0f0f0fff0f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00cc00cc00cc00cc00cc00cc00cc00cc
  | 3, 7 => 0xffff0000ffffaaaaffff0000ffffaaaaccffccccccffccccccffccccccffccccffff000000ff0000ffff000000ff0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00ffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 8 => 0xf0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffffffffcccc0000ffffffffcccc0000cc00cc00c000c000cc00cc00c000c000ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 3, 9 => 0xffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000ffffffff00000000aaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffffffff0000ff000000ff000000ff000000ffff0000fcfc0000ffff0000fcfc0000
  | 3, 10 => 0xf0f0f0f0f0f0f0f0f0fffff0f0fffffaaaaaaaaffffffffaaaaaaaaffffffff33333333330033003333333333003300fffffffffff0fff000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fffffff00000f0f0000ffff00000f0f0000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 3, 11 => 0xff00ff00f000f000ff00ff00f000f000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff00b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3ffff0000aa000000ffff0000aa000000
  | 3, 12 => 0xff00ff00aa00aa00ff00ff00aa00aa00cccccccccfcfcfcfcccccccccfcfcfcfffffff00ffffff00ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 3, 13 => 0xffffffff00005555ffffffff0000555555555555555555555050505050505050c0c0c0c0c0c0c0c00000000000000000ececa0a0ececa0a0ececa0a0ececa0a0000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffaaffaa00000000ffaaffaa00000000
  | 3, 14 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000aa88aa88aa88aa88aa88aa88aa88aa8800000000555555550000000055555555ff00aa00ff00aa00ff00aa00ff00aa00ffffffff00000000eeeeeeee00000000ffffffffaaaa0000ffffffffaaaa0000ffffaaaa00000000ffff000000000000
  | 3, 15 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa
  | 4, 0 => 0xffff0000ffffccccffff0000ffffccccffffffff00000000ffaaffaa00000000eeeeeeee00000000eeeeeeee00000000ffffff00ffffff00000000000000000000000f0fffffffff00000f0fffffffffffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ffff0000ffffffffffff0000ffff0000
  | 4, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a0000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00cccccccccccccccc
  | 4, 2 => 0xcccc000000000000cccc00000000000000000f0f00000f0fffffffffffffffff0f0f0f0f000000000f0f0f0f00000000cceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000
  | 4, 3 => 0xffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fffffffffffff0000000000000000000055555555555555555555555500000000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0ffffffffffffffff00000f0f00000f0f
  | 4, 4 => 0xffffffffff000000ffffffffff000000ccddccddccddccddccddccddccddccdd0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ffff0000ffcc0000ffff0000ffcc0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8fffffffffcfcfcfc0000000000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 5 => 0x5454545454545454545454545454545433333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaaf0f0f0f0f0f0f0f0a0a00000a0a0000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000
  | 4, 6 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaadd55dd55dd55dd55dd55dd55dd55dd55fffffafafffffafa0000000000000000
  | 4, 7 => 0xee00ee00ee00ee00ee00ee00ee00eef0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffffffff0000ffff5555ffff0000ffff555500000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff
  | 4, 8 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaa000000000000fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ffff0000f0f00000f0f00000abababababababababababababababab00005555ffffffff00005555ffffffffffff0000000000000000000000000000
  | 4, 9 => 0xffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff000000000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0f0000000f0000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00fa00fa00ff00ff00fa00fa00
  | 4, 10 => 0x3ff03ff03ff03ff03ff03ff03ff03ffffff0000f0f00000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff33303330333033303330333033303330ff00ff00ff00ff00f000f000f000f0000000000000000000ffffffffff00ff00
  | 4, 11 => 0xff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaa0000ffff5555ffff0000ffff5555fffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccfcccfcccfcccfcccfcccfcccfcccfffff0000aaaa0000ffff000000000000000000000f0f0f0fffffffffffffffff00550055005500550055005500550055
  | 4, 12 => 0x33333333303030303333333330303030ffff000088880000ffff00008888000000000000ff00ff0000000000ff00ff00fc00fc00f000f000fc00fc00f000f0000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aaffaaffaaffaaffaaffaaffaaffaaffff00ff00ff0fff0fff00ff00ff0fff0f
  | 4, 13 => 0x55555555555555555555000055550000ffffffffaa00aa00ffffffffaa00aa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0aaaaaaaaaaffaaffaaaaaaaaaaffaafff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffffffff0f0f0f0f0f0f0f0f
  | 4, 14 => 0xffffaa00ffffaa00ffffaa00ffffaa00cccccc00cc00cc00cccccc00cc00cc00fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 4, 15 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa
  | 5, 0 => 0xffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000
  | 5, 1 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c033333333000000003333333300000000ffffffffcccccccccccccccccccccccc55555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 5, 2 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffaa0000ffaa0000ffaa0000ffaa0000ffffffffccccccccffffffff0000000044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 5, 3 => 0xffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000
  | 5, 4 => 0xffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 5, 5 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 6 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000fcfcccccfcfcccccfcfcccccfcfccccc
  | 5, 7 => 0xffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fafa0000fafa0000fafa0000fafa0000f0000000f0000000f0000000f0000000
  | 5, 8 => 0x55005500550055005500550055005500ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c022222222222222222222222222222222fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 5, 9 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 5, 10 => 0xeeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffffffffffffffaaaaaaaa00000000
  | 5, 11 => 0xffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000ffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000
  | 5, 12 => 0xffaaff00ffaaff00ffaaff00ffaaff00fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0
  | 5, 13 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffaffffffffcccccccc0000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc
  | 5, 14 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x301402058005010030180b00140401402054005010030081400140400c130180050401203c11001404040050080050400703c0e00140d01003014025010030300b00140400c050280050240301c0600140800c07018005010030140200140400c02004005
  | 6, 0, 0 => 0xc2f01c1804417600c190b8180441760402d014180440060401f078180b00060340400c070181160ac1f0a81804429601003018110002860401e0601108000609c1007c07060116010260941804424600c2301c180882160100302c180800060401f078110740060100301c1c04400600c0503c1b0580060681901c18044176
  | 6, 0, 1 => 0x401f01c180f03b60403a0a8180440060341007c1e0601160e4030640706011600c1f0a8380442960340400c1f02c18600c3701c18044006010030d8050d400600c2301c110742160101f02c0f0540060100301c340180060403301c1804400600c1901c1808817600c1f0b832044176010030183106c00601003060110c0006
  | 6, 0, 2 => 0x102601c180fc2460100307c181180060100307c021140060200307c070d40060401f0781806c0060101007c4406c0060100310c1806c006010031080b0600060000400c0500800500c1901c1107417600c4101c180883b60101f01c400fc246010030183e06c00600c1901c320441760101001c060440060f4030140f044006
  | 6, 0, 3 => 0x401f01c3c07400600c2301c1806c21600c1f0601113000600c4101c110743b60101f01c180444b6010030140f06c00600c1f02c0f0580060100307c07128006010030180106c0060104900c070180060101f01c020540060100301c181200060240307c070d40060404701c180441760101007c0b0600060ac3a0a818044006
  | 6, 0, 4 => 0xc1f14c18044006010030303e0440060401f01c180443b6010030140606c0060401f0b818044176010031480f06c00600c2301c5104421600c3a0a8180442960402301c1804421600c1f01c3213c1760401f07850044006040070603c080006010030140206000600c1901c1813c1760100307c1806c4e6010030144d06c006
  | 6, 0, 5 => 0x1003168180440060341007c070603c60402a0140f044006010030140206c00601003030311640060100301c1b1600060105700c070180060401901c18044176010070181105400600c1f01c0205800600c1901c1806c17601003018111140061584107818044006040430a8180440060100304c0f1540060100315007060116
  | 6, 0, 6 => 0x406301c0f0440060401f0780f04400607c1e060111880060404101c180443b6010030140f1840060200301c420600060100307c0b1800060401f0a8180444e600c4101c180445f6010031083e17800600c4101c1806c3b60101f02c1805400600c1f01c1817400600c230141806c0060100304c5c15400616c0307c07060116
  | 6, 0, 7 => 0x106c0141806c00600c07060111ac2160101f01c6a0440060401f0481804400600c4101c500443b6010031a4050d000600c6801c1804421608c07060110542160401f01c180b0006010030d8070180060401f19c1804400600c07018110580060401f01c180380060f4661941804400607c070601119000600c2306011114216
  | 6, 0, 8 => 0x401f1c4180441760401f01c180883b60340400c070181b60640706011054176010031c01806c00600c41078180443b60100307c07008006010030181b00028600c19060111141760100307c0f1bc0060401f0f8181b8006010030140f0446d600c2301c0f0442160401f01c500f000600c1f02c180580060100307c3e170006
  | 6, 0, 9 => 0x401f060111e80060401f0603c11400610407060110543b60100302c0f1540060401f01c181e40060100307c7806c00600c41060111143b600c1901c0f0441760101f1dc180440061d81f01c180440060100307c070607560401f078180f000608c7401c180442160401f01c180447361c82601c180442460100307c0202c006
  | 6, 0, 10 => 0x10031fc0f06c0060101010c1806c0060401f01c0f0f00060100301c0604400609c031040706011607c070603c188006010030147e06c00600c07060111f41760340400c0503c1b600c4101c0f0443b60100307c071f000604007060110803b60401f01c181ec0060401f01c110743b60101001c0606c0060100302c0103c006
  | 6, 0, 11 => 0x100307c85060116010030303106c006010100140f06c0060100307c0704484600c070601120c3b600c4701c180441760100307c0b0600060100307c6902c0060100307c4406c0060100307c820440060100307c05008006010030140b03c0060100301c42204006010030183e0440060100307c3e2000060100307c130d4006
  | 6, 0, 12 => 0x1c81f094180442460401f01c180445f60100307c072300060401f01c1806c3b60f41f194180446d60401f22c1804400600c4101c180f03b60101007c1806c4e60100302c0f080006010030140f2280060401f01c182240060100301c180448860401f21c180442860100307c8602c00601003030070d00060401f07818044006
  | 6, 0, 13 => 0x40410781804400601066194180446d6010030140f2480060200301c0f15400600c2324418044216010070181b0540060409001418044006010070601123c0060100301c050080060100307c181bc0060401f01c1823800600c2301c18044216010030181b11400600c1f01c8d04400608c6c01c180442160406301c18044216
  | 6, 0, 14 => 0x1584101c180443b6010030140204400600c1f01c18044956010031080b03c0060100304c420600060100301c111600060100301c020180060100303c1b0500060100301c421640060100307c0b2500060401f01c500443b600c1901c180441760100301c02080006010030144d2480060100307c180449360340400c1f02c0f6
  | 6, 0, 15 => 0x401f01c1827000600c070181b0580060100307c020002860401f0601b05c28600c4101c180443b600c070601126c0060100307c070280060106c244180442160109a01c180440060101f194990446d60101f06011260006010030140f25c0060100503c1b0540060401f078180443b60101007c0b03c00600c2301c18258216
  | 6, 1, 0 => 0x100307c07284006010030140203c006010a007c070601160100327c070180060681f0b818044176010030480f0440062780308c070601160401f078180880060100307c3502c0060401f060111143b604007108181b80060200307c3e0600060340400c700601b60100301c0f038006010030141b2740060340400c1f01c026
  | 6, 1, 1 => 0x106c01c182582160401f01c0f0443b600c1901ca40441760101007c070080060101f01c1828c0060401f0a81804429607c07060111883b6010030145106c0060101f094400442460401f288180440060340400c1f1e01b6
  | 7, 0, 0 => 0xf40307c0706022001c0400c070d04203c0070100301c18044ae001cad00c4101c1806c0070100301c3204420001c042b007060112ac0070101011c0706011001c042a81f01c182a4007010a807c0706011001c0400c1f29c110742872981a07c070601105dc1001c18044200580070100307c0f08845001c0400c1f2941806c007034040401f01c0f045c0400c070d018154007
  | 7, 0, 1 => 0x100307c050601b001c040681f01c1806c007010030d8050601b001c1f08c7401c180440070105607c1804445001c0400c1f01c182dc0070100329c18044200a1c0400c1f060112d80070101f01c182d415001c0400c1f01c112d00070100307c87060110a1c042cc1f01c180440070100307c18044b2001c0400cb1060111142170100307c0706cb0001c0400c07060af080007
  | 7, 0, 2 => 0x100307c2e0604f001cad0404101c180440070100301c1107420001c0407c07060bd0540070101007c070d00f001c0407c6c060111140072f00307c0706011001c0400c0703c1105000700c1f01c180f016001c0400cbb0141107400700c072e81108016001c0400c0c060111140070100307c07060110a5c0407c0703c220540070100307cb904445001c0400c1f01c18044b87
  | 7, 0, 3 => 0x340400c1f01c18089c0400c1f0d4110002870101f0441d11415001c040401f01c180fc0070100307c8b06011001c0307c073085e058007010c107c070603f091c0400c1f01c18300007010b101c1804415085c0400c07108bf044007010030140f04445001c040401f01c112c00072f80307c2a0e011001c0d0100307c2e0601170100307c0702c0f001c0400c1f0608a114007
  | 7, 0, 4 => 0x101f01c1806c62001c0400c6301c180442170100307c1804445001c1007c07060220001770100307cc704445001c0403007060110540070100307c07060c6001c1007c07060110003b70100307c070601117dc0407c07060113140070101f01cb904415001c0400c1f01c183100070340800c1f01c18045c0400c1f01cc30440070ac1f01c2a06011001c0400c1f01c1806c3b7
  | 7, 0, 5 => 0x101007c07060110edc0400c1f01c2227400700c1f01ccd04416001c0d0100307c070d41170340400c1f06011331c040601111420054007010070140f04415001cb307c07060220580070101007c0703c1b001ccb07c07060110540073280400c1f29c18045c042a81f01c183240070101f01c1822815001c0307c1806c160002870100307c0703cb5001cc800c1f0a818044007
  | 7, 0, 6 => 0x34043541f01c18045c0407c860c4110540070100307cd406011001c0400c6601c180880070101f01c1804415001c1007c070601134c0070400706011080d2001c1007c070601105c287010d107c0706011001c0400cb101c0f0442170100307c183401b001c0d00c1f01c1806c1672980307c2e0601105dc0433c1f194990440072f80307c2a060110a5c0415c1f01cce060007
  | 7, 0, 7 => 0xe41007c0706011001c0d0100306407060117010032400506011001c0400c0c01c0f0440073681f01c1804416001c0400c1901c1813c0070100336418044d8001c0400c1f1481806c00700c7207c070603f001c0301c0f044550580070101f0941804415001ca600c1f01c180881770105607c0703c11001c0400c1f0d43106c0070100307c1806cd7001c1007c0706011358007
  | 7, 0, 8 => 0x340400c1f01c32045c0400c1f01c3213c0070100301c050449d001c0400c0f044450800070401f01c8706011001c0307c18088450580070101f01ce0044df001c0d0401f01c180441670100307c0703c8a001c0400c07060113780070100307c18044dd001c0407c91060110540070101f1b00703c11001c043701f36c180440070100307c2e0601b001c3d00c1f01c11074007
  | 7, 0, 9 => 0x100307c1806c003a9c0400c1f3a4113a000739c1007c0706011001c0400c1f04c181540070105707c182a445001c0400c1f39818044007010033940706011001c3d00c0706011080007010e438c1804445001c0400c07108180880070200307c070601b001c0d0100307c07060af7010e207c0706011091c0400ce101c180440070101f0f81804415001c0d010031c007060117
  | 7, 0, 10 => 0x400c070181b00181f01c18088150580070100307cef0601b001cbe07c2a060110540070100307c18044ee001cad0401f01c180443b70100307c183301b001c0400c1f0f8600440070100301c18044ed001c0400c41078180440070100307c1824845001c040401f0b8180440070100307c07060113b1c0415c0307c3e060007010e401c18044eb001cad00c4101c50044007
  | 7, 0, 11 => 0x29803064070601105dc1007c0706011000f570100307c2506011091c040401f01c180880073d00400c1f01c18045c0d0100307c070441d70240307c070601b001c0400cf303c11114007010c107c0706022091c0400c1f01c4f0740070100703c1108015001c043c81f01c180440070100307c2503c11001c392980307c07060117010f107c1804445001cf03541f01c181b8007
  | 7, 0, 12 => 0x2cc1f01c1107416001c0407c0706092054007010031a40506011001c0d010032ec05060117010d507c070601b001cfa00c1f01c180440073e40307c070601105dc0400c1f01cf80440070101f01c18044f7001c0400c1f02c0f0440070100307c1306011001c043d81f01c180440070401f01c110740005dc0400c1f2440f0440070100307c0714422001c080401f01c18044007
  | 7, 0, 13 => 0x1003064070601b001c0400c1f01c500443b70101f06011114d3001c0400c1f01c180446d7010dc07c6506011001c0400c1f0d43e06c0070101007c070d411001c040401f0601133000701003104050601b001c0d0100301c180442072980307c070c81105dc0400c1f3f4180442870100301c1813c20001c0400c1f060113f0007010033ec0706011001c0400c1f0f80f044007
  | 7, 0, 14 => 0x1003198070441d001cb301c18044200580070100307c1841845001c1007c070601b0580070401f4140706011001c0d0101f060111141570340400c1f01c78045c0407d040601140c00700c1f01c182d416001c0400c1f01cba0880074081007c0706011001d0100c1f4001111400701003198073fc11001c0400c1f3f81811400704007060110800005dc043cc0703c11054007
  | 7, 0, 15 => 0x2b4031041e06011001c0407d0b01c180440074280400c1f42418045c0400c1f060591140070100301c0514411001ca600c1f01c11074177010030603106c20001c0400c070449d080007010030e80706011001c0400c1f094400440070100307c1806d08001c0400c1f01c3206c0070409007c0706011001c1007c0741c1804400700c1f01c0f08816001cbe00c1f0a80f044007
  | 7, 1, 0 => 0x100307c0726422001c0407c073f8180540070100307c1825845001c0400c1f01d0e0440070100307ca70601b0a1c040401901c180440070105707c0703ca9001c031c81f01c180880070100301c3406020001c04390e301c0f0440070101f01c180450d001c032c407060110582170401f0a80506011001c0407c7401c180440073c00307c071b81d001c0400c1f43018044007
  | 7, 1, 1 => 0x3c00301c181b820001d140401f01c180440070100307c0706c1d001c040401f01c320440070101f44c0706011091c0400c1f01c1144800700c1f01cb904416001ca600c07060110801770100301d1104420001c0400c1f440180440071581f01c1804416001c0400c1f01c0f2480072b41007c0706022001c0307c11074450580070100307c180450f001d0107c0740011054007
  | 7, 1, 2 => 0x10034680706011001c0407c070605905400700c1f01c1822816001c040ac1f01c1808800700c1007c07060110edc0400c1f060114640074600400c1f01c1845dc1f1b007060110580070101007c07060af001c0400c07108110740070100307c9106116001c0400c1f01c060440070100327c0710818001c044541f01c18044007010f107c0703c11001c030300706011058007
  | 7, 1, 3 => 0x343d00c1f01c18045c1f01c11074150580070100301c1806c20001c0400c1f478180440070100338c050601b001c0407c07060960540070100307c071791d001c0400c1f01c184700070401f01c1846c11001c0400cbb0141806c007010030980706011001c040401f29c1804428700c180444508016001c0301c0503c110580070340400c1f03c11115c0433c1f19418184007
  | 7, 1, 4 => 0x100307c0713492001c0407c1806c450540074841007c0706011001c0407c0703c1134c00700c1f2183104416001c0400c070601148021700c1f01c1804416001c0400c072e80f0440070100307c070601147dc040401f01c110740070100307c0714022001cbe00c3a0a818044007010030982506011001c043041f01c110742470100327c071541d001c0400c1f078180443b7
  | 7, 1, 5 => 0x2b4031041804445001c0400c1f498180440070100307c0706125001c0400c1f0d00f1140070100307c1806c170a1c043040706011080247010102ec0506011001c07060110801505800700c1f0941804416001c0d0101f01c0f0441570105607c070603c001c0400c1f060114900070100301c0f04523001c0400c1f01d220740070100307c0506061001c041240307c070d4007
  | 7, 1, 6 => 0xf4031980706011001c00010030140f06c00600c1f0f81804416001c0d0100307c070604f70100307c070612b001c0400c07061220800070100307c180fc45001c0400c070181806c00700c1f01c180452a001c0400c1f01c0f1640070100301c5104420001c0407c07060a94a400700c1f2441804416001c0400c1f044b01140070112849c0706011001c040400706011080007
  | 7, 1, 7 => 0x100307c0704532001c1007c070a8180880070100301cba04420001cad10407060110540070100307c2506131001c0407c070d00f054007010dc0401f0601b001c0400c074c00f04400700cb108c0706011085c0d0401f01c180441770100307c074bc11001c044b81f194180440070100307c0703c96001c040681f060111140070100307c070612d001c0400c1f01c184b0007
  | 7, 1, 8 => 0x10034d80706011001c0d0100307c180c41b70101f01c180fc15001cad0401f01c110740070340400c1f01c11275c0400c1f01c3808800700c0703c1108016001c0400d3501c0f0440070100307c074d011001c0400c1f01c0204400700d3307c0706011001c0d2cc1f01c180441670100307c0f06c45001c031c81f01c110740070101f01c112c015001c040ac1f01c182bc007
  | 7, 1, 9 => 0x101f0601111462001c031c807060110800074ec0307c0706011001c5707c07060a9058007390e301c1804416001d3a0401f01c180440070340400c1f01c34061c0400c07060114e400707c231b00706011001c0400c1f01d380600070f40307c070601b001c0400c1f078180880070406307c0706011001c0400c1f060111143b70100307c3104537001c0400c07108181b8007
  | 7, 1, 10 => 0x113e07c0706011001c0307c07060114f4007034f000c1f01c181b9c0400c1f01c0f25c0070100307c1806c000a1c0433c1f1940f0440070101f01c0f06c15001c040401f03c111140072b41001c1804420001ca600c1f01c1813c1770340400c1f01d11045c0307c07060920580070100301c9904420001c040ac1f01c110740070340400c6601c18045d3c00c1f01c18044007
  | 7, 1, 11 => 0x401f5100706011001c0450c1f01c180440070102b01c1804420001cad00c4101c0f0440070100307cc20f85e001c0407c07060110543b700c1f08c0706011001c3d0401f01c180440070101007c0706142001c033cc0703c11058007010b307c0706022001c0407c07504110540073c41f01c1804416001c0400c1f500180440070100307c65060111b5c0400c07060114fc007
  | 7, 1, 12 => 0x3201007c0706011001c0307c23244180440072cc1f01c1804548001c040681f01c0f0440070100307ca206011001c1007c070601151c0070340400c0710818045c0800c1f01cc20600070100301c2207420001c0400c1f01c0f0fc0070340400c1f01c1806dc0400cd90601b0800070100307c07060220a5c0400c1f01c185180075141007c0706011001c0d00c1f06011114167
  | 7, 1, 13 => 0x340400c9f01c18155c000401f01c180443b60100307c0706011539c0400c1f0614d3314c70114b07c0706011001c0d07c07060110541670114a07c0706011001c043681f01c180440072cc1f01c1806c16001c0433c1f194180446d70100307c0752411001c0307c073f81805800707c070601134c16001c0400c1f0143506c0070100301c5004420001c1007c070601b000177
  | 7, 1, 14 => 0x100301c3410818001c0400c0754c1108000700c1f01c1816416001c0400c1f01c0f0443b75480307c0706011001c0d0100307c071441170200307c1804445001d5107c070601134c0070100307c1808845001c0d0101007c070601170100307c2a060110a5c0400c1f01d500440070100307c070e0af001c040401f01c1813c0070100307c0706c9d001c0400c1f01c1853d4c7
  | 7, 1, 15 => 0x2980307c070601b05dc3d00c1f01c9904400700c1f01c1825816001c0400c1f014180446d700c1f08c0706011085c0407c072fc115640070101f0b81804415001c0400d5801c0f0440070101f01c0f04462001d570341007c070601175580307c0706011001d550401f01c180440070401f01c2a0441d001c0407d5401c1804400701003198070601b001c0d0100307c07061227
  | 7, 2, 0 => 0x201f01c1804415001c1001c2a06011080007010030141803c1b001d5d0401f01c1804400709c0400c1f01c18045c0407c07060220540070340400c1f01cba045c0400c1f078110740070101007c180c41b001c1007c07060110015c70101007c070449d001c0400c1f2d41d1140070115b07c0706011001c0400d5a01c180440070100307c071003f001c0400c1f0d411114007
  | 7, 2, 1 => 0x101f01c3504415001c0407c18044cc054007010030781804420001ca60401f01c180441770100301c420601b001c0400c182d4450800070101007c0744411001c0400c070e011080007010d507c1804445001c0400c1f01c182bc297010101980706011001c0d00c1f01c0f04416700c1f01c1857816001c0400c1f01c0b0600070101007c070d018001c0307c1806c45058007
  | 7, 2, 2 => 0x401f01c1e06011001cad00c070601120c0070100307c0704565001c0d0116407c070601170100301c1804563001c0d0100307c075881870101007c0706161001c0400c19060111140070101007c0711011001c0400d6001c180440070100310c0706011001c0d00c7207c07060117010b307c070441d001c0457c1f01c180440070100307c070080f001cf00401f01c181b8007
  | 7, 2, 3 => 0x100307c180c48a001c043041f01c1806c2470100307c185a045001c0400c1f01c182d40070100307c070441d0a5ccf07c650601105800707c070601b05416001c0400c1f01d670440070100307c0706166001c1007c18044450580070105700c1f01c35001c0400c1f0b80f044007034ad0401f01c18045c0400c1f0141b074007010b11b00706011085c0d0100307c07264117
  | 7, 2, 4 => 0x200307c0703c11001c0307c07044b00580070100307c071441b001c0400c1f01c0f088007034040ac1f01c18045c0404007108180440070100301c4240011001c0307c070d00f0580070100307c182bc45001c042cc07060110800070100307c075341d531c0400c2601c180fc0070100307c071841d001c040401f01c1806c0070116907c0706011001c0400c1f0c811114007
  | 7, 2, 5 => 0x100307c070456c5adc040409f01c181540070100307c0f044cc001c045a81f01c0f044007010030b40506011001c0400c070614d0814c70681f01c1804416001c0400c1f078180b00070100301c1818420001c040401f1c418044007010032c40706011085c0307c070603f0580070340400c1f01c22075c0400c07060110802970101901c1804415001c0400c050601b080007
  | 7, 2, 6 => 0x10032180c0c411001c0400c0c01c18044007010032ec1804414001c040401f01c510440070101f01c182bc15001c0307c1901c180441770100307c072e81b001c0400c075bc180440070100307ca70616e0a1c0400c6601c990440070101f01c3204415001c041581f01c180440070100307c07180115b5c0400c1f0441d1140070340400c1f01c50045c0400c1f04c18088007
  | 7, 2, 7 => 0x100307c0713422001c0307c07060110583b70100307c07060115c1c043541f01c0f044007010030601111420001c0400c070140f04400732c0307c0706011001c0400c1f01c180886d70101f29c18044150a1c0400c1f01d6e07400700c1f01c0f06c16001c040401f01c184880070101f1b00706011001c0400cb1244180442170340400c0706022081c0307c2301c18258007
  | 7, 2, 8 => 0x10030640703c11001c1f01c18044620580070100307c072641b001c0407c6c244180440073700307c2a06011001c0400c1f060115cc0070101007c072e811001c0407c075c8110540070401f0a818044000a1c0400c1f0f8180014c70100307c07060115c5c0407c070441d05400700c7207c070601b001c0400c1f01c400880072b403104070603c001d0a0340400c1f0601b7
  | 7, 2, 9 => 0x1c81007c0706011001c0400c1f01c0f2bc0073047207c0706011091c0d0401f01c2a060117010070601108015001c0400c1f094180440070102b07c070601b001c0400c1f061771140070117607c072fc22001c042ec05060110540070100307d7506011001c1007c0703c1105800700d7407c0706011001c0400c3a01c180880070100301c185b820001cad0401f01c1806c007
  | 7, 2, 10 => 0x10035f80706011001c0400c1f0601b0017d70100307c180457c001c0d0100307c1e0601170100301c0513411001c0400c1f29c0f0442870117b07c0706011001c0d0100307c182d44570100307c0b06011001c040401f01c990440070100307d7a06011001c0400c1f244180440070417907c0706011001c0d0100307c070e01170417807c0706011001c000100307c0b03c006
  | 7, 2, 11 => 0xc1f0b81804416001c0400c1f610180440070100307c0760c11001c0400c1f01c600896b7010030980706022001c0400c0703c116080070118101c1804580001c0400c1f01c5c08800700c1f01d7f04416001c04390e301cb90440070100307c3e06011001c0400c1f01c180f03b70100307c071401b001c0400c1f01c180444e7010030e82a06011001c3d00c1f01c18184007
  | 7, 2, 12 => 0xf40307c1804445001c0400c1f638180440072f80307c2a06011001c0400cbb0140f0440070401f01c180458d001c0d010b307c070601170100307c0763011001c040401f01c2207400700c1f01c1862c16001c0400d8a01c1804400700c1f01c180458905dc04620e301c180440070100307d8706011001c0400c1f618180442870402d07c0706011001c046141f01c18044007
  | 7, 2, 13 => 0x100307c1804594001c0400c070d41b0800070101f01c1804593001c033881f01c180441770101007c0714011001c0d0100307c050601b70100307c0706192001c040401f01d910440070100307c130441d001c0400c071480f044007010106400706011001c0400c1f01d8f0440070100301c0f04420001d210401f01c1808800700c1f01c1808816001c0307c4101c180443b7
  | 7, 2, 14 => 0x10030d81f01c35001c0400c13060110800070100307c860f811001caa0401f01c181b80070100307c070441d1b5c0307c070d41105800700c1f0601133016001c0407c0f044450540070401f01c1804400659c0407c0706011654007010030e807060af001c0404007060220800070340400c1f01c18185c04390e301c180440070340400c070441d081cf900c1f0a818044007
  | 7, 2, 15 => 0x3541f01c1804416001c0400c07060110806d76640307c0706011001c0d0100307c18044457010030e8070441d001c0400c1f0604f1140070100307c1806ce8001c0400c1f01c3806c0070100307c185b8000a1c0400c07060111f4007010f107c0706011001c046601f01cbf0440070f41f01c1804415001c1007c070a81806c0070100301cf804420001c0407c650601165c007
  | 7, 3, 0 => 0x101f01c180459c001c0d0100307c070616e700c1901c1804416001c0400c6601c18184007010030300706059001c0400c1f01c180459b70100301c4004420001c1007c18044450001770100301c4d04420001c0400c1f01c116680070100307c7f0601b001c0400c072e822080007010032c40706096085c0400c070d40606c007010032ec0513411001c0400c1f0781806c007
  | 7, 3, 1 => 0x101f01c1813c15001c0307c070c8110580070100307c0706cb4001c042cc1f01c1806c0070101007c182d445001da007c07060110580070101f1b00706096001c0400c1f0449d1140072b41007c0714011001c040401f01c380440070101f01c18044d3001c0400c1f01c1167c007010036780706011001c0400c1f674180440072cc1f0601111416001c03104070601105c217
  | 7, 3, 2 => 0xc1f694070601105dc0400c660601111400701003098070441d001c1a07c07060110001770100307c070601b0a5c0400c1f061a406c007011a307c0706011001c3d00c1f01c0f0440070100307c3406045001c0307c07060af0580070100307c0706106001c0400da201c18044007010036840706011001c0d0101f01c180441570101007c1e06011001c045d8072fc11080007
  | 7, 3, 3 => 0x100301c5c04420001c0407c180c41b05400700c1f01c1107416001c046a41f01c180440070401f01c111b81d001c0407c070449d0540070100307da8060110a1c040401f01da70440073c00307c181b845001c0307c2301c180880072980307c180444505dc0400c1f444111140070100307da606011001c0400c0706c1d0800070100307c860c459001c0307ca706011058287
  | 7, 3, 4 => 0x101007c0706061001c04040070441d0800070100307c1806c45001c000100307c070080060106601c1804415001c0400c1f6b81b0740070101007c07060110a5c7207c07060110002476b4046b01f01c18045c0400dab060111140070101f01c3406015001c0407c07060116a80070101007c050601b001c0400c07180110816b70100307c3506c000a1d210401f01c11074007
  | 7, 3, 5 => 0x1003098076cc11001c1001c180446e0800070340400c1f01c0f045c0400c1f6c8180440070101f01d1104415001c0400c42060111140070100307c600c41b001c040401f01c185354c70100307c0703c4f001c3d00c1f01c180446d70100307c182d5b1001c0400c1f244182580070100301cba045b0001c0400c1f060116bc2872b4561040706011001c032ec0506011058007
  | 7, 3, 6 => 0xc2301c0506011001c0d0101007c070602272780400cb101c18045c0400dae0601b0800076d81007c0706011001c1007c0703c110001770401f01c18045b5001c0400c1f01c341800070100311c0706011001cf007c070606e0540070340400c1f01c3506dc0400c1f01c116d00074841001c1804420001ca607c070601105417707c07060111880005dc0301c1804420058007
  | 7, 3, 7 => 0x10cf07c6506011001c0407c070601b054007011bb07c0706011001c0400dba01c180440070102b07c070e011001c046e41f01c180440070101007c1804445001c0400c1f01c186e00070340400c1f04c18045c0400c1f6dc18044007010c107c1804445091c0400c9f060551140072cc1f01c0f04416001c1f06011114150580072b41007c1e06011001c0400c0706125080007
  | 7, 3, 8 => 0x105607c07060110edc0415c0301c420600070100307c07044b0001c0400c6601c0f0440070100307c076f811001c046f41f01c180440070101007c070616e001cad00c4101c180440070100307c1848845001d013c41f01d000440070100307dbc060110a1c0308c0706011000217010071081804415001c0400c1f014182280070100307c5104445001c0400c1f01c3c074007
  | 7, 3, 9 => 0x10030d80506011001c0400c1f2e8111140070100308c0706011085c0400dc301c180440070100307dc206011001cf000c1f01c0f1b80070100307c1e14011001c0427c07060550540070100301c180f020001c047041f01c180440070100301c4218011001ca600c1f01c0f0441770340400c1f01c40045c0400c1f060117000076fc1f01c1804416001c0d0100307c07134117
  | 7, 3, 10 => 0x34045d81f01cbf045c0307c2a0601171c0070102b07c07060110a5c0d0100307c07061c670101f01c1848815001dc50401f01c1804400700c1f03c1111416001c0400c1f06c1d0002870100301cc217820001c0407c0714411054007010030e80771011001c0400c1f094180fc0070340400c3a01c18045c0400c1f01c991840070100307c3402c0f001c040681f01c18044007
  | 7, 3, 11 => 0x10030601b080000a1c0400c1f01c18045cf70100307c07060110edc0407c07060117380070100319807060111b5c0407c07734180440070401f01c18045cc001c031c81f060111140070100307c18045cb001c0400c071080f044007011ca07c0706011001c0400c1f01c0f06c00700c1f08c070441d001c0407dc901c180440070100307c2e0601105dc047201f01c18044007
  | 7, 3, 12 => 0x102b07c1804445001c0d0100309807060117010c107c0703c11091c0400c9f01c0f1540070100307c3e2fc11001c0d0100307c0717011707c0703c1105416001c0400c1f04c1806c0070101f01c1804462001c0308c0706011080007011d107c1804445001c0400c1f740180440072b41007c1804445001c0407c072e8110540070340400c1f01c1b075c0400c1f26411114007
  | 7, 3, 13 => 0x100307c0706011751d0200c1f01c180441770101f01c9904415001c041581f01c180880070100307c2207445001c0400c1f01c0f488007034040401f01c11075c0400c1f01c1806c6d71c81f01c1804415001c040401f01c3506c0070100307c1806c0074dc0d0100301c1806c207010032c40706022085c0400c1f0601174800700c1007c1e06011001c040401f01c0f044007
  | 7, 3, 14 => 0x101f1b00706022001c0400c1f0601175c0070100307c5004445001c0400c0c01c180880070101007c1306011001c0400c1f01c4006c00700c1f01c18758d6001c0400c1f01c117540070100307c071341b001c0306407060110001770100327c1306055001c0d4841007c070601170100307c072e422001c0d00c1f01c180441670341007c07060111b9c0307c070604f058007
  | 7, 3, 15 => 0x76c0307c0706011001c0400c1808845080007034040400706011081c0400c070140f0880070100307c1833000531c0400c1f0141824800700c1f01c18045da001c0400c3a01c1806c0070100307c0700818001cca0100307c1806c0070200307c0706055001c0400c1f0d4310440070340400c1f6b81806dc0400c1f01dd906c0072cc1007c0706011001c047601f01c18044007
  | 7, 4, 0 => 0x100307c070e0110a5c040401f01c400440070101007c0713411001c043041f01c4004424700c1f0603106c16001c0307c070449d0580070101f01c2207415001c045d81f01cbf06c007010030300730811001c0400c1901c180441770101007c07060111b5c0400c1f0b8180440075480301c1804420001c0400c0703c11778007010037740706011001c0400c07061dc080007
  | 7, 4, 1 => 0x340400c072e811081cad0401f01c0f044007010cf07c18045e2001c0400c1f01c0606c007010100e80706011001c0800c1f01c1804400700c6601c1804416001de100c1f01c1804400700c7207c0703c11001cad07c07060111880070100307c860c422001c3d07c07194180440070100307c1878045001c0407c071401105400700c1f01c3406016001c0400c070601177c007
  | 7, 4, 2 => 0x400c070181100181007c2a06011114007011e538c0706011001c0400c1f244180880070100307c18044cc001c045a81f01c180440070100307c071801b5adc0400c2601c1806c007011e407c18045e3001c0400c1f01c5c06c0070106c01c0506011001c0d0100307c070603c7010030a80503c11001c0401c18088200540070100307c2506022001c0307c0744411058007
  | 7, 4, 3 => 0x100327c0717055001c0301c42060110580074841007c070601b001c0307c070601b0580070100307c3e06022001c040401f01c1b0740070106c01c1804400085c0400c1f0e011114007041e807c0706011001c0400de701c0f0440070401f01c180443c001c0900c1f01c180440070100307c0779811001c0400c1f01cb50740070340400c1f01cc2179c040ac1f01c0f044007
  | 7, 4, 4 => 0x2f80307c2a06022001c04040070601b0800070100307c350f811001c031c81f01c40044007010032c4070441d085c040401f01c600456b70401f01c18045e9001c0400c1f01c990446d7010100980706011001c0400c07060b50800070340400c1f0601b0a1c0433c030140f0440070101007c0717011001c0400c0759c11080007010c10980706011091c043541f01c18044007
  | 7, 4, 5 => 0x100307c182dc45001c0400c1f01dec0600070401f01c1804416001c0407c182d445054007010e301c18045eb001c0307c07060117a95c7010b307c1804445001cc107c070601105824700c9f01c1815416001c0407c070e0110540070100307c1806c14001c041581f01c110740070100301c0f08820001c0400c1901c180440070340307c2301c18045c0310407060110003b7
  | 7, 4, 6 => 0x100307c07061ee001c0400c4101c180443b70101007dae0601b001c0307c07061220580070100307c1806c007b5c0400c1f01c8a07400715c0807c07060a9001c0400c1f06011114297010031c00706011001c0407c6c01c1107400700c1f01c5104416001c046801f01c18044007010e438c0706022001c0400c1f01c185a000701003030070441d001c0407c1e06011054007
  | 7, 4, 7 => 0x7c41007c0706011001c0400cf301c0f0880070100307c070081b001c0400c1f29c18044287010f107c0706022001c0400c072e4110800070000400c1f02c180018040ac3a01c1804400700df007c0706011001c0d0100301c0f0445570100301cba06c20001c0400c1f0614d1154c77bc0307c0706011001c0415807060110800070100307c1818445001c0400c1107445080007
  | 7, 4, 8 => 0x10070441d08015001c0400c1f094110740070101f01c18044150a5c000401f078180440060100301cc21085e001c031c82601c180440070101f0141806c15001c1007c070a80f0440070340400c1f06022115c0307c070606e7d0007010037cc0703c11001c0307c072e8110580070100301c1822820001c0307c077c8180440070106c01c1804420001c1f01c2a06011188007
  | 7, 4, 9 => 0x100301c1804420001c0400c1f244110740070101f01c18088d3001c0400c1f01c18045fa70100301c3403c55001c0400cbb014180440070101f01c187e5f8001c0400c0703c113600070100307c1e03c11001c0407c070614d0554c70101007c070603c001c0400c07060117ddf670101001cba04420001c0400c0703c117d40070100307c0f2d445001c0407c0706061054007
  | 7, 4, 10 => 0x101f0601111415001c0400c1f0f811074007010037f40706011001c0400c25060110800070100327c1f0f818001cbe00c1f0a8182bc00700c1f08c070601b001c0d0101f01c180881570101007c073085e001c0400c6301c0f0440077f00307c0706011001c0307c07264110580074040307c0740022001c0400c1f0616e114007010032183104420001c0400dfb01c18044007
  | 7, 4, 11 => 0x100307c0703c110a5c0400c1f19c180440070100307c0706177001c043700307c1806c0070101007c1806c000a1c0438c07060110020470100307c0503c1b001c0307c070601180c0078080307c0706011001c0400c1f0b8188040070ac1f01c1804416001e0007c0706011058007010032441804420001cad00c4101c180443b7010b307c0703c11001dff010037f807060117
  | 7, 4, 12 => 0x10030e8070e011001e0707c070601105800700e0607c0706011001c0d0100307c07060b5700c1f01c5004416001c0307c2301c510440070401f01e0506011001c0400c07018180440070100307c0703d4d531c1007c07060113480070100307c0703c61001c1007c2301c1804400700c1f01c2207416001cbe00c1f0a8110740070101f01c185b815001c0400c3e06011080007
  | 7, 4, 13 => 0x100307c1206011001d0200c4101c1804400701003014180460c001c0400c1f01c920740072b41007c070603c001c0400c1f04cc206000700c070602208016001c0400c1f82c180440072f8030a81804420001c0d0100307c0703c2270101007c0782818001c0400e0901c180440070340400c1f01e08045c0415c1f01ca9074007034040401f01c1806dc04390e301c11074007
  | 7, 4, 14 => 0x340400c1f0441d115c038441f01c18044007010030140f044000a1c0307e1001c180440070100307c0706142001c0400cbb014182480070100307c18228000a1c0415c07060a90800070100307c3506c45001c043c41f01c110740070100307c180460f001c0400c0c060110002870100307c0f04445001c040400703c111540070100307c180460e001e0d00c1f01c18044007
  | 7, 4, 15 => 0x340407c6c01c18045c043c4070601108000707c0706011188d3001c0d01003030070601170000308c070601108580d0100307c072e41170100301e1404420001c0433c1f194180880070100307c0703d6e001c0307c0784c118480070100301c1824820001c040401f06022114007034041581f01c18045c0400c1f01c181846d70102601c1804400091c3d00c1f01c18044007
  | 7, 5, 0 => 0xc1f01c3804416001c0400c1f060111146d70115f07c070601b001c0400c1f0f8181b80070101f01c3506c15001c0407c070441d34c0074500307c1804615001c0d01003060111142070340400c070140f045c0400c1f01c222c00070101f01c0f04415001c040681f0b8180440070100307c071403c001c0d0100307c070608a72b4031040706022001c0400c3a01c18044297
  | 7, 5, 1 => 0x340400c1f01c18045c0400c1f874180440078700307c0706011001c0407c13060110540070401f01c180440086dc0400c1f01c188680070101007e1906011001c0400c1f01c180461870100307c4004445001c0307c1e060110580070100307c4d04445001c046601f01e170440070101a07c0706022001e160100307c0706011700c1f060b511416001c0d0101f01c11074157
  | 7, 5, 2 => 0x101010c0706011001c0400c070143403c0070100307c072581d001c0400c1f880180440070340401c1804420055c0d0100307c250601170401f01c180440005dc0487c1f01c18044007010030e81804445001d0100c07400110800070100301cfe06020001c0400c1f01c590740070100706011080d3001c0400d580601135c0070100307c0706011879c0d0100307c860c4117
  | 7, 5, 3 => 0x100307c6901c34001c0488c1f01c180440070101f01c4d04415001c030401f01c180f00070100307c188881b001c0400c0706059080007010031fc0703c11001c0400cb101c1806c2170100307c0706011885c0d0100307c910601170100307c07060220edcb307c07060110580070112e07c0706011091c0400c1f438111140070101f01c18044151b5c045d81f2fc11114007
  | 7, 5, 4 => 0x103a01c1804415001c0400c07108180014c7894043041f01c18045c0400c1901ca40440070100301c1825820001c1007c07308181b80070105607c070601b001c0307c07060110582974501007c1804445001c0d0100307c3e0601170100307c1b07445001c0407c07060221880070100301c1804624001c040401f01c182d400700c1f0141806c16001c0407c0710011054007
  | 7, 5, 5 => 0x10030981804445001c040681901c180440070100307c1303c11001c0400c1f170111140070101f1b0070601b001c0400c1f078180f0007010031980706011001c0407d0c0601105400701003030070601b001c0307c070614d0594c70100307c0789811001c0400c1f01c180447370101007c0703c22001c0307c070606105800700c070441d08016001c0400c1f01cb906c007
  | 7, 5, 6 => 0x100307c3402c18001c0d0100301c0f044207010036c81804420001c0400cb101c5104421700003064070601105d80d00c1f01c180881670122838c0706011001c0d2f80307c2a060117010031a40503c11001c0400c1806c45080007010036940706011085c0400c070140f06c007010102c40706011085ca600c1f01c180441770100307c60044455ade270401f01c18044007
  | 7, 5, 7 => 0x340415c1f01c182a5c040400c01c1804400703404390e301c18045c1007c070601105c2170100307c180462a0a1c0400dab01c180440074841007c1804445001c040401f01cb904400700c1f0601111416001c0400c1f01c0f0446d70401f060111b845001c0400e2901c18044007010cf07c650441d001c040681f01c320440070101f01c1b07415001c040401f0441d114007
  | 7, 5, 8 => 0x101001c0503c11001c0407c07180110556b70102601c1804415001c0407c6c01c5104400700c631040706011001c0400c07108180440070340400c1f01c18249c0400c1f0b818088007010038b40706011001c0307c07060118b00070101007c070608a001c0407c07170110540070100307c180462b001c0400c1f2183106c0072b403104070441d001c0400d1301c18044217
  | 7, 5, 9 => 0x34043c41f01c18045c0400c1f8cc180440070100307c070fc1d001c0407c07062320540070100307c078c40f001c0400c1f01c18046307010030e80703c11001c0433c6506011080007010070601b08015001c0400c1f0941806c0070100307c8601c34001c0400c1f01c188bc00701003030070c411001c0404018044450800070100307c070462e001c0307c070616e058007
  | 7, 5, 10 => 0x100301c112c020001c0400c076f811080007011bd01c1804420001e370401f01c180440070200307c0706022001c1f01c18044150580072f80307c180458d001c0400c1f2441806c0070100307c7106011001c0400c070d00f0800073701007c2a06011001c0400c1f01c188d80070101a07c070441d001c0400e35014180440070340400cf301c0f045c0400c1f01c188d0007
  | 7, 5, 11 => 0x100307c1833022001c040680706011080007010032e81111420001c040401f094180440070123c07c0706011001c0400c420f818044007010c107c2506011091c0407dae0601b0540070100301c180fc20001c0400c1f0f81806c0070101007c860c411001c0307c07400118ec0078e80400c1f01e39045c040401f01c1804400700c1f8e018045b5001c043041f01c18044247
  | 7, 5, 12 => 0x100307c0706242001c0307c0706011904007010e207c0706011901c0d4040307c074001170101007c9106011001c0d0100307c073f81870100301c180463f001c0400c1f01c110743b70340407c070601134dc0400c1f0605900028755c1007c0706011001c0400c1f060111e80070100307e3e06011001c0407c07060118f40070100307c0706122001c0400c1f0603c114007
  | 7, 5, 13 => 0x100307c3e40011001c0400c1f01c189180070101007c0706011139c0400c0703c1b0800070101f01c1107462001cc800c4101c180440070100307c9114411001c0400c1f3085e1140070101007c0706245001cbe00c1f0a81806c00700c4101c1804547001c0400c2601c0f044007010039100506011001c0400c8601c420440070100307e43060110a1c0400c1f060b506c007
  | 7, 5, 14 => 0xc1f01c0f04416001c0401cba044200540070401f01c0f0446e001c0400c1f92418044287010e438c070601b001c0400c07060110803b70340400c1f01c18165c0400c2f01c18044007010039200706011001d2107c0706011188007010d507c0706022001c1f01c180446e188007010030642e06011001c0407c070601191c2470100307c072e811001c040401f0f818044007
  | 7, 5, 15 => 0x401f01c1808816001c040401f638180440072f81007c2a06011001c0400c1f6b80f06c0070340307c070441d059c0d0100307c07060967010070601108062001c0400c1f92c18044007010030640706022001c0400c1f0b83204400700c1f01c3506c16001c0d0100307e4a0601170000310407060110ed80400c1f04c5c0440074841007c0703c11001c0407c070603c054007
  | 7, 6, 0 => 0x100307c070c822001e500100307c070601170101f01c180464f001c0400cf301c0f06c0070105607c0714011001ce20401f01c18044177010039380506011001c045901f01c18044007010f107c070601b001c0400c070601193400733c3d07c6506011001c040400703c110800070101f01cc217815001c031c81f01c1804400700c1f08c1804445001c0407c0706011930007
  | 7, 6, 1 => 0x101007c0706092001c0407c1806c150002870100307ca7060220a1e5300c07060113480070100307c2e0441d001c0400c0503c1106c0070340301c1804420059c0400c1f01c0f4b40070100307c0704652001c0400c2601c40044007011d107c0706011001c0d0100307c1806c45700c7207c2506011001c0400c079440f0440072b41007c0706011001c0307c1306011058007
  | 7, 6, 2 => 0x100301c1815658001c0400c1f01c0f0f00070100301c1804657001c04040f301c0f04400700c1f01c4d04416001c049581f01c1804400707c2301c1804415001c3d00c1f014180440070100307cd90601b001c0400c0f0445511400700c1f01c18044161b5c0400c1f954180440070001007c070603c00180400e5401c180440070102b07c0706011001c048001f01c18044007
  | 7, 6, 3 => 0x100307c0764411001c0d0101f01c1806c157010036400706011001c0400c2e06011080007034040401f06011115c0400c1f9701806c0070100307c0796c11001c0800c1f01c110740074040307c074001b001c049681f01c18044007010032c4050601b001e590100307c070601170101f01c1806cd3001c0307c6801c180440070100307c070881d001c0307c0710011058007
  | 7, 6, 4 => 0x10035600f04445001c0400e6001c1804400700c1f01c180446b001c0400c07060220800075d81f01cbf04416001c0d2b403104070601170100307c113301d001d3a0401f01c0f0440070340400c1f01c3403dc0400c9f07c070d40070100397c0706011001c0400cbb014180880070100307e5e0601b001c030e807060110580070101f01c180465d001c0d010cf07c65060117
  | 7, 6, 5 => 0x105700c0703c55001d0a0100307c1806c0070126300c1f01c18045c040681f01c1813c00700c1f01c1b07416001c0400c1f03c1b0002870340400c1f01c180fdd010401f01d000440070101007c073f818001c0400c1f9881804400701003064070c811001caa00c1f01c181b80070200301c1804420001c0400c070626148c0070340400c1f01c112c1c0401c0f04455054007
  | 7, 6, 6 => 0x112838c0706011001c0400c1f060119a1d37010d507c070441d001c0307c2301c0f0440070100307c0704667001c049981f01c180440072f82b07c2a06011001c0400c070d41108000700d7801c1804665001c0400c18044cc080007010039900706011001c0400c1f0601b0902870100307c0754c11001c0407c1808845054007034040681f01c18045c041581f07818044007
  | 7, 6, 7 => 0x100307c070626f001e6e0401f01c180440070100307e6d06011001c0400c1f9b01804400701003064070441d001c0301c1806c200580070340400c1f01c0f06dc0307c07180110596b70100307c186bc1b0a1c03098070601105800700c1f01c180466b001c040401f01c18164007010cf1986506011001c0307c07170110580070100307c070626a001c0400c1f9a41806c007
  | 7, 6, 8 => 0x101007c079d811001c0400c1f01caf0740070100307c071f81b001c0400c1f060b51140070100301c111549d001c0400c1f01c180467570101f01c18046749cdc0400c1f01c51258007010d501c1804420001c1007c070441d05800755e7200c1f01c18045c1007c070a8180440070401f01c1804671001c040401f01c182580070100307c070d094001c0400c1f9c018044007
  | 7, 6, 9 => 0x10cf07c650601b001c0307dae0601b0580070100301c3501811001c040401f0601b1140070100307c1e06011001c0d0101f01c18044627
  | 8, 0, 0 => 0x100307c079ec180440082b40307c07060110580080100307c07060110027a8010039e41f01c180440080100307c07060115640084040400c1f01c180880080101007c8601c180440080100307c0784c180440080101f01c187e4110540080100307e7801c180440080100307c07060117a800800c1f01c1803c110580080100307c18044221140080127700c1f01c18044008010030401f01c180880080100301c1804445080008
  | 8, 0, 1 => 0x100307c07244180440080000400c1f01c185354c70100307c074c0180440080000400c1f01c181840070000400c070441d0800070340400c1f01c1806c0080101f01c18044220540080100301c180445e0800080000400c1f01c180442970100307c07094180440080000400c1f0141806c0070100307c4101c180440080100307dae06011114008010cf00c1f01c0f0440080100307c8601c31044008000042cc1f01c18044007
  | 8, 0, 2 => 0x3c00307c07060110580080117600c1f01cbf0440080100307c070627d0440080101f6b80706011054008010c100c1f01c180440080000d0100307c070602270100307c07060220740080100307c079f01804400800c1f01c18044200580080100307d3501c180440080100307c070f81804400815c0800c1f01c180440080100307c07814180440080100307c07060113480080100307c2301c180440080105700c1f01c18088008
  | 8, 0, 3 => 0x101007c070601106c0082f80307c070a8180440080100307c07308110740080100307c07062800440080100307c07060b50440080100327c1f01cc20600080100307c079fc180440082b40400c1f01c180f0008034040401f01c180440080340400c1f01c18044a98010039f81f01c180440080000400c1f06011114007010c100c1f0941804400800c1f01c18044160016b8010cf00c1f01c180446d80101f01c180441534c008
  | 8, 0, 4 => 0x407c07060110540070100307c18044450002880128300c1f01c18044008010032ec1f01c180440080100301cc2060110800080100307e8201c180440088e80400c1f01c180440082b40307c4101c180440080100307c070601191c00800cf307c0706011058008a040400c1f01c180440080100307c070614d0880080100307c0703c110880080000400c1f01c185b80070101f01c18044157e00080100307ca701c18044008
  | 8, 0, 5 => 0x4040400c1f01c110740080100307c070601171c00800c1f01c2a06011058008034a60100307c07060118484030401f01c180440080100307c070601153c0082980400c1f01c1813c00800c1007c07060111b80080100307e8401c180440080340400c1f01c182fc1180100307c18534113300080100307dae01c0f0440080100327c1f06011114008010030401f01c110740080100307ce301c18044008010032c41f01c18088008
  | 8, 0, 6 => 0x100307c070601100286833c0307c0706011058008010032c407014180440080100307c07060110001780101f41007060110540080100307c07060117d00080100307cd901c180440080100307c07060119d00084040400c07060110800080109f07c07060110540080101f01c18044150002880100307c07060110021b80100304007060110800080100307c0736c180440080340400c1f01c180444580100307c0706011002858
  | 8, 0, 7 => 0x10032c40706011000218000040401f01c180880070100307c07060118300080000d0100307c070441d70100307c07060220028980100307e5e01c180440080340400c1f01c180445e80100307e8801c180440080100307c07060220002480000400c1f01c3506c0070105700c1f01c11074008010035601f01c180440080100307c07970180440080117600c1f01c180880080000400c1f01c0f04400701003a1c1f01c18044008
  | 8, 0, 8 => 0x100307c0706011a2c0084280400c1f01c180440080000d0100301c180442070100301c180441d0800080100307c0703c110002880100307c07a2818044008010032ec1f01c182480080100307c07061d60440080105700c07060110800080101007c07060112a40080104900c1f01c1806c0080100307dfe01c180440080100307c07060118540080000400c1f04c180440070100307c07308181b80084500400c1f06011114008
  | 8, 0, 9 => 0x4840400c1f060111140080100307c180446e1140080000400c1f01c40044007010e400c1f01cb90440080100307c07060117dc0080000400c1f01c4d0440070100307c070601b1140080100307c079a4180440080100307c07194180440080100307c07534110740080000400c1f01c180446d70100327c1f01c0f0440080100307c07060110902882980400c1f01c1806c00889c0400c1f01c180440080100307c07060bf06c008
  | 8, 0, 10 => 0x101007c07060111140080100307e8d01c18044008000045d81f01cbf0440070340400c1f01cc20601180101007c0706011002408298040401f01c180440080101007c07060bf0440080118800c1f01c180440080100301c18534110800080100307c070628c044008034049c80307c070601180000400c3a01c180440070100327c1f04c1804400800c1f01c1804422058008010032c41f01c110740080100307c070601105c218
  | 8, 0, 11 => 0x101007c07060113240080129000c1f01c18044008010e400c1f01c180440080000400c1f01c1b07400700c1f01c18044163580080100307c07a3c180440088dc0400c1f01c180440084840407c07060110540080119800c1f01c180440080101f01c180446e0540080100307c07294180440080118107c0706011054008010cf07c071941804400800c1f6b80706011058008010032c407060110800080100307c07a3818044008
  | 8, 0, 12 => 0x100307c07014180440080100307c070441d0002480000400c070601b0800070100307c86060111140080100307c0706022a5000855c0400c1f01c180440080000400c1f01c600456b70000400c2601c180440070117600c1f01c110740080000400c1f01c5c0440070340400c1007c0706011801003a4c1f01c180440080129200c1f01c180440080100307c07060110029186b40d0100307c070601180100307c07060118ec008
  | 8, 0, 13 => 0x1003a581f01c180440080100307c07060110002180100307c073f8180440080117600c07060110800080100307c1901c18044008001210401f01c18044007a540400c1f01c180440080000307c07060110580070001007c07060111b8007000040401f01c11074007011280401f01c180440082b4041581f01c180440080101007c07060111780080100307c07180180440082f80400c1f01c18088008035010100307c07060118
  | 8, 0, 14 => 0x100307c070d41806c0080100307c07060220580080100307c073081806c0082f80400c1f0a8180440080101f21807060110540084600d0100307c07060118010c100c1f01c180fc0080100327c1f01c5c0440080000404007060110800070340400dac07c070601180000400c1f6b81806c0074840400c1f01c0f0440080100307c0703c111b80080100301c18044200002480100307c6901c0f0440080100307c0706022054008
  | 8, 0, 15 => 0x100307c070601160800800c1f01c1804416520008010038d41f01c180440080100307c07060310880080340400c1f060111140080100307c070601165c00800c9f07c07060110580080100307c07060118a80082b40400c1f01c180440080100307c070610008800800c1f01c18044160002880340400c1f01c180441d80340400c1f01d090601180100307e9701c180440080100301cc2108180440080340415c0307c07060118
  | 8, 1, 0 => 0x10032ec1f014180440080000400c1f01cc21780074040400c1f01c1806c0080100307c070601135c0080340400c1f01c185341180100307c07060117880080129a00c1f01c1804400801003a641f01c180440080100307c07060110029880100307c180441b1140080100307c07060d00440080101007c07308180440080100307c0730900044008010030401f01c1806c0080000400c1f01c180f00070000400c072e811080007
  | 8, 1, 1 => 0x101f01c180441b0540080100307c070441da700080000400c1f0601b0002870100307c07a6c18044008010039101f01c18044008010031581f01c180440084e80400c1f01c0f0440080340400cb107c070601180100307c070b8180440080100307c0706011001f680340407c07060110540083c00400c1f01c180440080100307c07148180440080100307c07060110800082f80400c1f01c182bc0080100307c8601c0f044008
  | 8, 1, 2 => 0x10033881f01c180440080100307c0706011000ea80105700c1f01c1806c0080100307c4101c180880080100307c07338180440080100307c070d00f044008a780400c1f01c180440080000307c2301c180440070100307c0790c18044008404040401f01c180440084040400c1f01d000440082f80400c1f01c110740080100307c6c01c180440080100307c07060116240080100307ce906011114008a740400c1f01c18044008
  | 8, 1, 3 => 0x100307c18044453a00080000400c0703c11154007012a200c1f01c180440089b80400c1f01c180440080100307c07062a1044008010039381f01c180440080100307ea001c180440080100307c073bc180440082f80400c07060110800080100307e4901c180440080100307c07060113300080100307c070441d0540080100307c07060110029f80000d0100307c070601b70100307c070601b074008010033cc1f01c18044008
  | 8, 1, 4 => 0x100307c070614d06c0080000d0101007c070601170101007c07060110740080100307c0703c1106c0084840307c07060110580080100301c180442005400800c1f01c180446e0580087fc0400c1f01c180440080340400c1f01c18044248010570401f01c18044008010c100c1f01c180880080100307c070441d0580080100307c070a8180440080100307c07060119c40080340400c1f01c0f044008034045d80307c07060118
  | 8, 1, 5 => 0xa940400c1f01c180440080101007c070614d0440080100307c0706011420008010cf00c1f01c180440080100307d2701c180440080100310407060110002180100301c18400110800080101f01c180441540c008010032c41f01c1806c0080100307ea401c180440080100307ca701c180880080100307c18044a91140080100301c180442005800801003104070141804400801003a8c1f01c180440080000400c1f06022114007
  | 8, 1, 6 => 0x2980400c1f060111140080100301cba0601108000800c1f21807060110580080100307c182fc11114008010032c41f01c510440082b40400c4101c180440080101f01ce0060110540080100307da501c18044008010102c41f01c180440080100307ca701c180442880101f01c18044a9054008a980400c1f01c180440080100307ce301c180880080100301c180c4110800080000407c0706022054007010032ec1f01c18088008
  | 8, 1, 7 => 0x400c1f01c0f0880070100338c07014180440080100307c0706022000178000040401f01c1806c007010032ec0701418044008010033c41f01c180440080100307c07060110003b80000400c1f01c182d40070100307c070601b0002480100307d1301c180440080100307c4101c110740080117600c1f01c1806c0080100301c180442048c0080100307c07061f90440080105700c1f01c182a4008010e400ce301c18044008
  | 8, 1, 8 => 0x100307dae01c180440080000400c1f0441d1140070100307c180445e114008034be0100307c070601180101007c07060110002480101f01c18044450540080100307c6601c180440080100338c07060110002180000400cb101c18044217010c100c1f01c11074008011760401f01c180440080100307c0703c112a40080100310407060110800082980407c07060110540080101f01c182fc110540080100307c07061af06c008
  | 8, 1, 9 => 0x407c6c01c180440070100307ca701c110740080340400c1f01c18044158010c100c07060110800082780400c1f01c180440080100307c07060114dc0080000400c0c01c180440070000400c1f01cb90440070340307c07060110580080100307c07060115b00080100307c070601134c0080100301c1804420348008010aa00c1f01c180440080100307c072500f0440080100307c070601105c288000041581f01c18044007
  | 8, 1, 10 => 0x100307c07108180440080340400c1f01c180441680101f01c180445e054008aa80400c1f01c18044008010030d81f01c1806c0080100301c1803c111540080e40400c1f01c180440080000400c18044450800070000400c070140f0440070100307c07194180880080100307ea901c180440080000400c1f01c1822800700c1f01c180441b058008aa00400c1f01c1806c008010037941f01c18044008a9c0400c1f01c18044008
  | 8, 1, 11 => 0x100327c1f01c181540080340400c1f01c180c4118010e700c1f01c180440080000400c1f2183104400701003aac1f01c180440080000400c1f01c180440070100307c0703c111140080100307c070441d0014c80340400c1f01c184001180100329c0706011080008010dc0401f01c180440080100307ce301c110740080000407c070441d054007010032ec1f01c110740080100307c0721c180440082980400c1f01c0f044008
  | 8, 1, 12 => 0x11e400c1f060111140080100307c07ab418044008010e400c1f01c180880080000400c1f244180440070100301c18044200014c80100307c07060117ac0082b40400c1f01c180443b80100307cc20601111400800c1f01c18044160015c80100338c07060110800080100307c07062ac0440080000401c18044200540070000400c1f094180440070100307c0704455074008010032ec0706011080008010ac00c1f01c18044008
  | 8, 1, 13 => 0x10cf00c1f194180440080100307c07014180880080100307c070601b0540080100307d0401c18044008010030401f06011114008012ae00c1f01c180440080100327c1f01c180440080101f01c18044156000080000400c1f0f8180440070100307c07060110002880100307c070441d0001780100307c1804445001d380100301c18044550800080100800c1f01c180440080100307c07060112ac0082f80400c1f01c1806c008
  | 8, 1, 14 => 0x105700c1f01cc20600080000400c0703c110800070000307c07060220580072f8040401f01c180440084040400c1f060111140084080400c1f01c18044008000be00c1f0a8180440070100307c07060110016d80100301c18044200001780100336407060110800080100307c07060117780080100307c07060115200080100307eb001c180440080101f01cc2060110540080100307c071801808800801003abc1f01c18044008
  | 8, 1, 15 => 0x100307c070600f088008010030681f01c180440080101007c07060110540080000415c1f01c182a40070100307c070441da2c00800004390e301c180440070100307c070610006c008010032401f01c1804400800c1f01c18044a9058008ac40400c1f01c180440080100307c0741c180440080100307c07308600440080100307c07060220002180100307c070601b0580080100307d0501c180440080340400c1f10407060118
  | 8, 2, 0 => 0x100307c073080f044008012b300c1f01c0f0440080000400cf301c0f0440070105700c1f060111140080100307ca7060110002880101007c07060110580082b40400c1f01c18088008000043c41f01c18044007034043040307c070601180100307c180444578c0084040407c07060110540080100307c07062b20440080100307c070603106c0080100307c07194110740080000400c1f01c182480070100307c2a01418044008
  | 8, 2, 1 => 0x340400c1f29c07060118010cf00c1f014180440080101007c07060310440082980307c07060110580080100301c18045f7080008ad80400c1f01c1804400800c1f01c182fc110580080100307c07060110020480100301c65060110800080101007c07061000440080000d0100307c1804445701003ad41f01c180440084500400c1f01c180440080100307c180441d1140080100307c0706011002b480100307de701c18044008
  | 8, 2, 2 => 0x100307c18534111140088e80d0100307c070601180010100c1f01d000440070100307c07ae0180440080100307c07060220800080000400c1f01cfe060007010e400c1f01c110740080000407c070601134c0070105707c0706011054008adc0400c1f01c18044008010030401f01c0f04400800c1f01c18044450580080100301c050600f0440080100307c070611b0440080340400c1f01c188e41180100307c0706011188008
  | 8, 2, 3 => 0x340400c1f01c180454c82f8040ac1f01c180440084040400c1f01c0f0440080100307c07060220016b80100307c4101c1806c00801003ae81f01c180440084840400c1f01c180440080340400c1f38c070601180100307c07060119600080100307eb901c18044008010036041f01c180440080000d0101f01c180441570100307c6901c180440080340400cbb07c070601180101f01c180441d0540083c00400c1f01c18088008
  | 8, 2, 4 => 0x12bd00c1f01c18044008010033cc1f01c180880080000400c1f01c18258007010032180c01c1804400800c1f01c180445e05800800d7807c07060110580080340400c1f01c18044558af00400c1f01c180440080100307c07180110740080101007c07062170440080100307c07014110740080100307ebb01c18044008010e400c07060110800080100307c073f4180440080000400c1f01c18164007010032c41f06011114008
  | 8, 2, 5 => 0x301c18044200580070000d0100307c0703c117010b107c07060110540080000400c1f0601b1140070340400c1f01c180441783c0043541f01c180440080105700c1f01c0f0440080100301c60060110800080100301c05060110800080100307df301c180440080100307c070441d0002180101007c4101c18044008010c100c1f01c1806c0080101f01c180441537c0080101f01c18534110540080000307c070441d058007
  | 8, 2, 6 => 0x100307c65060110002880100301c1803c11080008b040400c1f01c180440080100307c18044450002480100318c1f01c18044008010c10401f01c18044008012c000c1f01c180440082b40400c1f01c110740080117600c1f060111140080100307c8601c180440080100307ca701c1806c0080100301c18044200002180100307c070601136000801003afc1f01c180440080100307c070a8180880080100307ebe01c18044008
  | 8, 2, 7 => 0xc1f01cc2060110580080000400c1f01c3403c007010cf00c1f01c1808800801003b0c1f01c180440082b40400c07060110800084280d0100307c070601180100307c180c41106c0080100307c0703d4d0440080100307ce301c1806c008012c200c1f01c180440080000433c1f194180440070000407c070601b054007010032ec1f01c1806c008000040401f060111140070340400c1f7f8070601184e80400c1f01c18044008
  | 8, 2, 8 => 0x3c00400c1f01c110740080114500c1f01c180440080100307d4401c180440080000400c1f01c180fc0070100307c070441d0800080101f01c18044150002480103d00c1f01c18044008010032c41f01c0f044008010033541f01c180440080117607c07060110540082f80400c1f01c380440080000400c1f01c112c00070340400c1f01c650601180100307c070d018044008000ad00c4101c180440070101007ca701c18044008
  | 8, 2, 9 => 0x101007c07060111540080000400c1f01c0f06c0073c00400c07060110800080122800c1f01c18044008304031c81f01c180440080100307c070601b0001780100307c070441db100083200400c1f01c180440080340400c1f01c180440080100307c070601151c00800c1007c07060110580080101007c07060110014c80100307c07060114a40080101007ce301c18044008000040681f01c18044007010102ec1f01c18044008
  | 8, 2, 10 => 0x100307c0703c110002480000407c07060111880070100307c07062610440080117600c1f01c0f0440080100307c05060110002882f80400c1f01c18044298034043900307c070601180000400c1f01c180443b70100307c07b1818044008010033cc1f01c110740080100301c18044200016b80101007c0736c18044008012c500c1f01c180440084040307c07060110580080100307c07060110017d80100301c1804420001f68
  | 8, 2, 11 => 0x100307c071941806c0080100307c07060110015c82980307c070601100017815c0307c07060110580080100307c073a4180440080340400c1f01c600601180340400c1f01c05060118010b307c070601105800855c0d0100307c070601185540400c1f01c180440080100307c070a811074008000040401f01c0f044007010033cc07060110800080101007c070601100017894c0400c1f01c180440080100307c0706011b1c008
  | 8, 2, 12 => 0xc1f01c18044166d40082980400c1f01c180441780100307c1804445054008010cf00c1f01c11074008012ca00c1f01c180440080101f01c18044150027380340400c1f01c180442180100301c2a060110800085740400c1f01c180440080100307ec901c180440082f80400c1f060111140080000d00c1f01c1804416701003b201f01c1804400800c1f01c180441d0580080100307c07060114880080100307dae01c18088008
  | 8, 2, 13 => 0x100307c18044450580080100307c7f01c18044008034ad0100307c070601180100307c8601c181640082f80407c070601105400800c1f01c18534110580080100307c07078180440080100307c07060b51140080101007c07194180440080100307c0706011002cd80100307c070601140c0080000400c1f0b81804400701003b301f01c180440083c00400c1f01c181b80080100307c07b2c180440080340400c1f01c1803c118
  | 8, 2, 14 => 0x100307c07060940440080100307c070141806c0080100307c07060112c00080000400c1f01c350440070000400c1f060113300070100307c180c4111140080100307c0738018044008012cf00c1f01c18044008010c107c070601100024800cb107c07060110580080100307c18400111140080000800c1f01c18044007010e400c1f01c1806c008010cf00c07060110800080000400c1f01c1808800701003b381f01c18044008
  | 8, 2, 15 => 0x104900c1f01c180440080100307c07044220740080100327c1f01c180880080101f01c18400110540080000307c070601b0580070100307c180466811400800c1f8e00706011058008034f00100307c07060118010e40401f01c180440080100307c07060220002880340400c1f01c180442080100307c07061a40440080101f01c1804415058008011980401f01c180440080100307c071801806c0080100307c0706011b40008
  | 8, 3, 0 => 0x100307c0706011b48008012d100c1f01c180440080101007c07180180440080100307c070600f06c0080101007c07014180440085d80307c07060110580080101f38c07060110002480100307c07060110024082980400c1f01c180440080101f01c180c411054008000043541f01c180440075440407c07060110540080100307c070601b0002182f80400c1f01c0f0440080340400c1f01c180456b80340400c1f01c18045178
  | 8, 3, 1 => 0x100307c41060111140082b40400c1f01c1806c0080100307c07180310440080100307c0706011b500080001007c07060110580070100307c2a060110002880100307c07060111140080340400cf307c070601180100307dae01c11074008012d300c1f01c180440080100301c18044220800080100307c0703c110540080100307c070601148000800c1f01c18044160002480000400c1901c180440070100307c3a01c18044008
  | 8, 3, 2 => 0xc1007c07060110001787fc0d0100307c07060118010031c81f01c180440080000400c1f29c180442870340400c1f01c2a0601180101007c070600f044008010036b807060110800080100307c070601147400833c3d00c1f01c180440080000400c1f01c182bc0070100307c07b5c180440080100307c0703c110580080000400c1f01c320440070100307c0706011b580080101007c07060110002180100307ed501c18044008
  | 8, 3, 3 => 0x100307c182d4111140080100307c0706011b640080100307c0706011b600083c00400c1f01c1806c0080100307c070601b0800082cc0307c07060110580080000400c1f01c110740072f80400c3a01c180440080101f10407060110540080100307c2601c1804400800cb107c2301c180440080112800c1f01c180440082b4040401f01c18044008010c100c1f06011114008010035e41f01c18044008010035e01f01c18044008
  | 8, 3, 4 => 0x10033cc1f01c1806c0080101007c07060110800080100307c070441d0002884840400c1f01c18088008010ac00c0706011080008010c107c07060110540080100307c0706011634008012db00c1f01c180440080000400c07060110800070100307ca7060111140080340433c0307c070601180100307c0706011b680080000400cbb01418044007010030b41f01c180440080100307c07308180014c80100307c070601b0016b8
  | 8, 3, 5 => 0x100307c050601106c0080127200c1f01c180440080100301c18044202ac0080100307c07060110019680100307c4101c0f0440080100307c07060113ac0080100307c18044450014c80100307c07060116000080101007c07060110016b80100307ce3060111140080100307c07944180440080000407c1804445054007010032ec1f060111140080100327c1f01c110740080100307ca701c185b80083c0040401f01c18044008
  | 8, 3, 6 => 0x10bb07c0706011054008011e400c1f01c18044008010103cc1f01c18044008010e20401f01c180440080100307c072e8110800080100307c0704c18044008010cf00c6601c180440082f80307c07060110580080100307c18044551140080100307c070a81806c0080100327c07060110800080100307c070d4180440080100307c0730818044008012b300c1f01c180440080100301c18044200002880101f29c0706011054008
  | 8, 3, 7 => 0x101007c070a81804400800c1f01c1804416994008012dd00c1f01c180440080000400c1f03c111140070100307c8601c18088008010030401f01c18044008010c100c1f01c180442480100307c18044450001786b40400c1f01c180440080340400c1f01c1804422800c1f01c18044150580080101f01c18044150014c8010c100c1f01c0f0440080100307c0706011001d380101f38c07060110540080100307edc01c18044008
  | 8, 3, 8 => 0x101f01c18046740540080100307c8601cc204400800c1f01c18400110580080105700c1f01c181540083280400c1f01c180440080100307ca701c0f0440080340400c1f6b8070601182b40400c1f01c500440080003d00c1f01c180440074040400c1f01c180440080100307c070441d002b48b780400c1f01c18044008010cf00c1f01c1806c0080101f01c18044550540080100307cc20f818044008010035601f06011114008
  | 8, 3, 9 => 0x4600400c1f01c1804400801003b801f01c18044008010c100c1f01c400440080100307c0703c110014c8010036b01f01c18044008010cf0401f01c180440080101007d2701c180440080100307ce301c0f0440080100307c07618180440080100307c07060110002980000407c0703c11054007010032ec1f01c0f04400800c1f01c180c4110580080101f01c18044150001780100307c1804445854008012df00c1f01c18044008
  | 8, 3, 10 => 0xc1f01e13060110580082b4030401f01c180440080100307c070601120c00800c1f01c18045ea0580080340400c1f01c180880080000d0100307c070601170000400c1f01c1813c0070100307c0703c111540080100307c07424180440080105700c1f01c180440084840400c1f01c110740080100307c070601178c0080100307c070446e0740080100307c07062e10440080100307c65060111140080100307c070614d0014c8
  | 8, 3, 11 => 0x400c1f0603106c0070000400c1f01c1127400700c1f10407060110580082b40400c1f07818044008010032ec1f01c4d044008010030ac1f01c18044008011b600c1f01c180440080100307ee201c18044008000b307c07060110580070100307c0703c110001780101f01c65060110540080100307c07060116d4008010b107c6c01c180440084840400c07060110800080100301c180446e0800080001007c0706011000177
  | 8, 3, 12 => 0x10cf00c1f01c99044008298040681f01c180440080000400c6601c180440070101007c07060110880080100307c0706011002e580100307ee401c18044008010c100c2601c180440080340400c9f07c070601180000400c1f01c340600070100307dae01c1806c0080100307c07062e3044008010e400c1f060111140080100307c0706022b1c0080340400c1f01c180442888940400c1f01c180440080100307c070614d044008
  | 8, 3, 13 => 0x10e407c07060110540080100301c18044203600080101007dae01c180440080100307c60060111140083040307c0706011058008b980400c1f01c180440080100307c0506011114008000f000c1f01c181b80070100307c0706022488008000a600c1f01c180441770000400c1f01d110440070100307c8601c11074008404043c41f01c180440080100307c070601105000800c1f01c1804416848008010032c41f01c18044008
  | 8, 3, 14 => 0x101f01c05060110540080100307c1803c1111400800c1f29c07060110580080000400c07108180440070100301c18044206c000801003b9c1f01c180440087140400c1f01c180440080000400c1f01c1806c0070100307e3801c180440080100307c18044456c40080100307c18044450002180100321807060110800080100307c071940f0440080000307c1804445058007010032c41f24418044008010aa0401f01c18044008
  | 8, 3, 15 => 0x101f01c18044150002180100307c0706011002e980100307c0706011002898000043041f01c180442470000400c9f01c1815400700c1f38c070601105800800c1007c070a8180440082b40400c1f0601111400801003ba01f01c180440080001f01c180441505800700cbb07c07060110580080100307c07060110002480100307c07060117300080117600c1f01c180440080100307c076a0180440080101f01c6006011054008
  | 8, 4, 0 => 0x340400c07060110800080100307c0c01c1804400800c1f01c18044550580080101f01c1803c110540080000400c1f01c184880070100307c070441b0740080100307eea01c180440080100327c1f01c1806c008010e400c1f01c0f0440080100307c07060116bc0080000400c1f01c510440070100307c070601b00028800c1f01c18044160014c8010032c41f01c18044218000040401f01c180440070340400c1f01c11074008
  | 8, 4, 1 => 0xc1f01c18044160001783c00400c1f06011114008010dc00c1f01c180440080100307c071800f0440080000400c1f01cba0440070101007c07060110002880100301c180441b0800080100307c18044450800080100307c070140f0440080100307c07060110006d8035210100307c070601182980400c1f0b8180440080340400c1f01c180446e82b40407c07060110540080100307c180444535c0080100307c0706011002eb8
  | 8, 4, 2 => 0x31c81f01c180440070100307c070602211400801003bb41f01c1804400894c0400c0706011080008010030d81f01c1804400801003bb01f01c180440080100301c18984110800080100307c0703c11000218aa00400c1f01c180440082980400c1f01c180880080000307c0703c110580070100307dbc01c180440080100307c18044450016b80100307c07060bf0880080101027c1f01c18044008010b300c1f01c18044008
  | 8, 4, 3 => 0x100307c074441804400800c1f01c65060110580080340400c1f2180706011801003bb81f01c18044008000040ac1f01c180440070100307c07060110027382b40400c1f01c0f0440080101f01c18044150016b800c1f01c18758110580083c00407c0706011054008000ad0401f01c18044007010033cc1f060111140080101f01c18044200540080000400c1f01c990440070100307c86060110002880100307c07308bf044008
  | 8, 4, 4 => 0x4840400c1f01c1806c0080000400c1f01c500440070100307c0706022b600082980400c1901c180440082f80400c1f01c18044008010032c41f01c18258008010037a01f01c18044008010f307c07060110540080100307ef101c18044008010cf00c1f01c181840080100307c0706011002f080100307c07180110016b80000400c1f01c220740070100307c0706011a700080100307c2a06011114008bbc0400c1f01c18044008
  | 8, 4, 5 => 0x10e407ce301c18044008010cf00c1f06011114008012f300c1f01c180440080101f01c2a060110540080100307c070441d2c00080100307c07060110540082980400c1f01c320440083c00400c1f01c0f0440080000400c07060220800070101007c07060111880083e40400c1f01c180440080100307c0703c1108000800c1f10407060110001780100307c0706022b68008bc80400c1f01c180440080100307c07044a9074008
  | 8, 4, 6 => 0x112e00c1f01c1804400800c1f01c05060110580080340400c1f01c180441b80100307c07308180880085440400c1f01c180440082980400c1f01c11074008010033cc1f01c0f0440080100307ef501c180440080100307c0706011bd0008484040401f01c180440080100307c07060110580080101007c07060111b80080100307c180441b0002883900307c07060110580080100307c07060119940080100301c18044a9080008
  | 8, 4, 7 => 0x100307c07060119a000800c1f01c18044160002180000400c1f060b51140070100307c070a80f0440080000400c1f01c380440072980400c07060110800080100307c07062f70440080100307c070441db580080100301c182fc11080008bd80400c1f01c180440080100307c8601c1806c0087c40400c1f01c180440080001007c070a8180440070100307c070441d11400800c1f01c6006011058008010cf07c0706011054008
  | 8, 4, 8 => 0x100307c072e8180440080000400c1f07818044007
  | 9, 0, 0 => 0x307c07060110580070100307c07180180440080100307c0701418044008010e400c1f01c180440080100307c07194180440080000400c1f01c0f0440070100307c07060110001780100307c07060111540080100307c07060110014c80100307ce301c180440080000407c0706011054007010032ec1f01c180440080100307ca701c180440080000400c1f06011114007010c100c1f01c180440080100307c4101c18044008
  | 9, 0, 1 => 0x4840400c1f01c180440080100307c07060111b80080100327c1f01c180440080100307c07060110002880000400c1f01c180440070100307dae01c180440080100307c0706011088008010cf00c1f01c180440080100307c070a818044008010033cc1f01c180440080100307c07060110016b83c00400c1f01c180440080100307c07060110800082b40400c1f01c180440080100307c070600f0440080100307c0706011000218
  | 9, 0, 2 => 0x100307c07060110740080105700c1f01c180440084040400c1f01c18044008010030401f01c180440080100307c07308180440080000400c07060110800070000400c1f01c110740070100307c07060111780080100307c07060111140082980400c1f01c180440080100307c07060bf0440080100307c07060112a40080000400c1f01c180880070100307c070601106c0080340400c1f01c180440080100307c8601c18044008
  | 9, 0, 3 => 0x100307c07060310440080100307c07061000440080100307c07060110580080100307c07060110540082f80400c1f01c18044008000040401f01c180440070100307c07060110002480117600c1f01c180440080000400c1f01c1806c007010032c41f01c180440080100307c070614d0440080000d0100307c07060117
  | 10, 0, 0 => 0x400c1f01c18044007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03e0701fc31fe0fe07e7f9c780003c00030000001fe7ffe000070000300e00007e1f9fffffe00000003fffffff800000007ffffc00fffff801fe0780003c66036c03301fffff0000000000000000007e1f9fffffffffffffc0000000000
  | 0, 1 => 0x1e0000f0000c000000799e786606c33000280700019c6750000000000000ffffffffffff8001fc000f0380001fe7ff000000019801b00cc07e7f9f87fffc399fc93fccfe000000000000000000fffffe660006606c00000003fffff9d800
  | 0, 2 => 0xfffff800000000000000000000001fffffffc00000007fffffff800003ff000007fe01c7fffe3ffff3fc7fffe07818e00007019831be0cc07e7f9f80f81c0000c0380001f87e71981b0cd9a8bb1ccd96779d40000000000003ffffe00000
  | 0, 3 => 0xffc007fe003e0ff0007f9fff80f81c0000c0383f81f9fe7e1c63f0e1cf23ff0e18621847818e3c07330c00387e6f9e000000019801b00cc066799400001fffff003ffffe00000ffc007fe003e0ff0007f800078e703c78c37003c79e779e
  | 0, 4 => 0x1ffc1ffffffffffffff001ff800f83fc000007f8e03e0701fc31fe0fe0001f8000001fffff0000000000000fffff80000000ff0007f800399f93cc995d138cc9a6218affc007fe003e00000000000000ffe007ff07c03ffe01800
  | 0, 5 => 0xffc0070000300ff0007f800380f81c07f0c7f83f81f9800fffe07fe003e0fffe07ffffc00000000000000330199e6500000701fc000fffff801f8380f800000000383f81f9800ffffff01fc31f0000000000380f81c07f0c7c0000000000
  | 0, 6 => 0xffc00001ffc1fff0007f8003ff001ffe60fefff301fffff1e39c0f1fb0df00fde7ffffc7e06c3f66a3ec73365fffffffc1b7fe003e0ff0007f9ffc78e703c78c37003c79e700000380001e001c00f00785e187ff803fff03fc7ff8007818
  | 0, 7 => 0x1981b0cd9a8bb1ccd90019c000e00007e007c03f01f9fe7e03e000000000ffffffe60006606c33000280733659de75fffffffe003e000000000003ff001c0000c03fc001fe7e7000007fffffffffffffffffc78e700078007003c79e7786
  | 0, 8 => 0xffc007fe003e0ff000000000190120ce6516c0f31b9be6d1fc1f8fe03ce01f01f81806000e000078007003c79e1786e000070000300ff0007e1f9c7e0003f00038070001fe7ffffc0000000000ff0007f800078e703c78c37003c7800798
  | 0, 9 => 0x1981b0cd9a8bb1ccd967600380f81c07f0c7c00000000001e3800f1e00dc00f0079de787f07fc07f0c7c7c07e067e7000007ffffc00000007fe01c7e06c3f66a3ec03301fffff000007ffffc1bfffffe67ff466f923319529070c9b9c675
  | 0, 10 => 0x1981b7ffffcbbfffffe77ff400001ff800003ffffe007f8198000cc000a01c0006719d400ffe007ff07ffc001fe7ffe03e00fe03ce0e0fe07e606380e01c0780c7383c01f97e71e39c0f1e30dc00000799e7878e703c00030003c79e779e
  | 0, 11 => 0xffffff000030000000000000600603060826003061856141981b732657441ccd9676628780603c60836003061e779e000007ffffffffffffffe0038007fc000fc038007ff87e7180180c19a09b00cd86779d787fffc3fffcffffffe01800
  | 0, 12 => 0xe000070000300e0cc07e7f9f80001ff800c03fc001f87ff00000701fc000e0fe0001f83ffffffffff00000001ffff8fffffffe003e0ff0007f9fffffffffffffffc00001fffff000000cd9a81b1ccd96679d7ffffffffffffc03c79e779e
  | 0, 13 => 0xfffffffe67fe4ff33f8180606606c00000000733659d800e03e07fffff1f0000000000000001fffff003fc000007f8000007fffffff00fff807fff8718e3c78cc8c03c7818f99fe3e07f1fc3dfe0fe07fffffffffe00000003fc00000000
  | 0, 14 => 0x1fc1ff01fc0e0e0fe0019f800000000000fffffffe000071981b0cd9a8bbe33269886280000000000003fc00000000fffffffffffe000000000003ffffe00000003ffffe00000e03e0701fc31fe0fe000000380001c0000c03fc001fe7ff
  | 0, 15 => 0xf98007cc003a0fc0007f1fdc780003c60036003001e779e003ff801ffc1f00fff807ffc780003c7ec36c03f79fffff1981b000000001ccd96779947f07e3ffff3fc7c07e060181981b0cc000a01ccd967600000e000078007003c79e779e
  | 1, 0 => 0xfffff80000000e0fe07e6003f8ff1fc7fcf7f83ff9fffff1fc1f8fe03ce0e0fe07e7f9c78e703c78c373fc38618861003ffffffffff00fff807ffc07e0e03f830f07fc07e17861981b0cd9a8bb00c18615850600603c78c26003c798579c
  | 1, 1 => 0xffc00001fffe000fffff801c6606c3366a280733659de751e39c70e1cf2300f1e79c187e11e3f0e19e638f0e385614e03e0701fc300e0fe07e7f9ffffffff99ff93fccfe6619a198000cc000a01ccc06779d7ff001ff800f8003ffe01800
  | 1, 2 => 0x180000c19809b00cc06779d46606c3366a2ec700019c675fffff8000000000000001fffffffffffffffc00001e679ee03e0701fc31f1f01f81806066000336602ec733019de75e03e0701fc31fe00007e1f9ffff8000000003fff81ff800
  | 1, 3 => 0xffc1b7ff9abfbffcd97ffffc00ffe007ff07fffffffffffe1ffff0ffff3ffffff86618799f93ccfffd7f8cc9a6218a003ffffe003e000fff807ffc00fffff80007ffc00001ff8003800f1e301c00f1e785e7b80f803f80fc7c7c07ff981f
  | 1, 4 => 0xfffffffffffffe0fe07e7f9fffffffffffffffffffff80019b9b0cdfa8bf1cfd97f7fdc780003c00030000001e6000e67e48cd9ab441ccd91899cb80f81c0000c0383f81f98001e0180f19a0db00cd87fffffffffe00000fffffffe007f8
  | 1, 5 => 0x1981b0019801b1ccd967799781fffc0fffc7f8fffe01800fffffffe003e0ffffffffffc00ffffffff07fffffe01ff800000001ffc0000fff8000006606c3366a2effffff9de75000000cd9a8001ccd90019c0000003c78c003ffffe00000
  | 1, 6 => 0x1fc1b0ff9a8fb1fcd967f9f47f07e3f80f383fccfe6619a1fc1f8ff9bcfb1fcdfe7f9f78718fc3813c83fc08600000000007ffffffffffff801ffc7f07e3f80f3807006404010fffffffffffffff0007f9fff87001c3800c83fc00018061
  | 1, 7 => 0xf1e300000f1e001e63fffffc07f0c7fffffffffe71981b001980bb00cc0677997ffffe00000003fffffff807fffe07fffc3fffffe07ffffc78ffe3c7ff37c03fffe7f9e1e0000f1e30c000f1e799e7bff06dffffffec0000000000
  | 1, 8 => 0x1e01c0f0030c00001e799e7b99f81cc990d138cc806218afffff800000dc000007fe01b99f93c0811d138c082620021e39c0f1e30dc00f1e79dffc7ee7c3f7ee3fc73f7dfffffffffffffffffffffff801fe06606c3fe6f3ec733659de7d
  | 1, 9 => 0xe03e07fffff1fffffffe7ffc000003f7ee00073f7c007f81e39c0fdfb8ff00f1e79dfff80f81c07f0c7c0330199e65fffff800003e0fffffffe01c7f07e3f80f383ffffffffff00000000000001ccd9000003fffffc0000c03ffffffffe7
  | 1, 10 => 0x1fc000fe000e01f000018060000003366a2ec0000000675000000cd9a800fffff8019c380f81c07f0c7f83f8199fe5fffff80000000000007fe00000ffe0000000003ffe018000000070000000fffff801f8380f81c07f0c7c03c01e1786
  | 1, 11 => 0x1e39c000000dc0000079c01800ffe007ff07c03fffff8071fc1f8fe03ce01f01f81800380f81c07f0c7fffffff9fe70000000000000e0fe000000000001ffffff83ffffe007ffe03fff01fff1fe0ffffe7f9c00f80007f007c03f8001800
  | 1, 12 => 0xe03e07ffffc00ffffffe7fe380f81c07f0c7f83f81f9fe0e00007f000300e00007e1fffff001ffffff83ffffffe7ff000007fe00000ff000001fe3fffffffffffffffffe00000ffc1fffe003e0ff0007f9fffffffe3c78cffc03c79fff9f
  | 1, 13 => 0xe0000701fc300e0fe07e1f9c00e00007e007c0330199e651ffff801ffcff00fff81e003ffffffffffc7c0000000000fffff801fffff00fffffe01f80001c0000c0000000000001ff9f8ffe3cfc1ff1ff9de78780703c00c3000007806018
  | 1, 14 => 0xfffff801fffff000007fe01c00001f37fa003ffffe007f01981b00000000000000000000000000000003ffffffffe7fff9c7ffe33fcfff1e7fdffc00001fffff07fffffe007f8000000f1e3000fffff801e63ffffe3366a2effffffffe75
  | 1, 15 => 0xf00000000000781e786606c3f7ee2ec73f7d9dffdfffffffffffffe0fe0001f8380f81c07f0c7c0000198665ffc007fe003e0ff000799ffbffffe00000003ffffffe000ffffff01fc31ffffffffe00078ff03c7fc37c03ff9e7f9e
  | 2, 0 => 0xe03e0701fc000e0fe07e7f806606c3fe6f2ec7f37f9de7df9bfb00000000fcff97f6003fffffc07f0fff83f81fffe7e03e00000031f000007e601ffffffff800f83fffffff800fffff8f1e30dcffffffffe7878e700000000003c79e7000
  | 2, 1 => 0x1ffff8fe67ce41f33f8180607fe7e3ff8f3f003c79e779efffff800003e0000007fe01f80f81c0000c7f80001f9fe7000007ffffc00ff00000000380f81c07f0c7fffffffffff0000000000000e0fe07e7f9c190120c8051000c01a02008
  | 2, 2 => 0x1ccd96779d4000000066006c0000198665000007ffffc00fffe0001fe3ffffe3f80f383fffffff818fffffffffffffff000001fe380181c3873c0ffc386188611fb9f0fdfb8ff00f1e79de7b80f80007e007f83f81f9fe7
  | 2, 3 => 0xffffffcdfebbf0000000000380f81c07f0c7f80001f8000e0460f0204700e302080000399f93c0190c138cc9a62182fffff8000000000f1e79c003fe001ff000f83f0001fe7ff1fc1f8fe03ce01f01f8000606606c3366a2efffffffffff
  | 2, 4 => 0xff00000000380001c07f0c6f83f81f9fe71981b0cdffcbb1cfffe779d7ff1ffff81ff83fc0fe060180001b0019a81b00cd900600380f81c0190c1380c8060182ffffffffffc00fffffffffe0000000000000003ffe01800
  | 2, 5 => 0x1f8000fc000e000000799e7b80f81fffffc7fffffe007f8e07e4f0265704e332680000399f93cc995d138c0006218ae67e4f3200340e332698862800001fffffffc00001fffffe67e4800003440000018800bff001ff800f83ffffffe7ff
  | 2, 6 => 0x1c0380e00c201f001800003e6001ff800e83fc001fc7fffe39c7f1e33dce0f1e7fdffc78e703c78c37003c79fff9fe03e000000000fffff80000381183c0811c03fc38618861000000019801b00cc00019807ee703f78c3f073c79ff7ff
  | 2, 7 => 0x3ff8ffffcff00fff80606000001ffe6a003ffffe007f8000007fffffff00000001fe3e6fec00000003ffffffd800fe3fc00000000fffffffe003ffffe3c000303ffffffff9e003e0001ffc1f00fff80600000000007e006c03f0199fe5
  | 2, 8 => 0x1ffc1f000000000006606c3366a2ec73fff9de751981b7ffffc00fffffe77fe3f8ff00000000383ff9ff800000007ffffce0fffff801fe06606c3366a2ec733659de751fb9f0f1e30ff00f1e7ffe7f81f83c0ff1c7f8ff83f9fe7
  | 2, 9 => 0xe332698862bfffffffe6afec0000000000fffffffffffff1ccd96779d46606c3366a2ec0000000000000007ffffc00fffff8019c000001ffff0003ffffe007f81ff9f8f1e30fc00f1e79de7800001fffff00000000007f8
  | 2, 10 => 0xfffff80000000ffffffffffffff8000000003fffffff800fffffffffffe0ffffffffffc00001fffff00383ff8007f81e3ff8f1ffcdf00f1e79de7800ffe00000003ffffe01800fffff800003fffffffffe01c78e703c7ff37c03c79e779e
  | 2, 11 => 0x198000fffff801980000003366a2ec0330199e75ffffff01fc000fffffffff8000001fffffffc0000000000000007ffffc00fffff801f83ff001ff800c03fc001fe7ffe1c638000032300000062007ff07fff80ff83fc07ffe7ff
  | 2, 12 => 0x1e3ff8f1e30dc00ffff9fe787f07e3366a3ec733659fe75e1c0070e1cf20ff0e18601840000000000003ffffe007f8003fc001ff01f00ffe0060006606c3366a2ec73f7dfffff000000019801b1ccd9667997ff001fc000f03fc001fe7ff
  | 2, 13 => 0xffc007fe003e01c0007f9ffc6606c3366a2ec0330199e651fb9f0fdfb8ff000000000000000000000003fc386188611e39c0f1e30dc00000000000000003c000003ffffe00798000007ffffc00fffff801e607f07e3fe6f3ec733659de75
  | 2, 14 => 0x1fc1f8cd9a8bb1fcdfe7f9d478e71fffff373fffffe77fee0380701f831fe0fc07e7f9fffffe00000003ffc79ff000e00007019831b00cc066799478e703c00037000001e779e1fb9f7ffffcff00000000003ffffe3f7ee3fc0000000000
  | 2, 15 => 0x1e0000f1e30dc00000799e7bff183ff811f83fc083fe7fff9bfb7cdfebbf000000000007f06c3f80a3807c06406018000000fdfb800fffff801fe380f81c07f0c7f83f81f87e7ffc1b7fe003e0ffcd97fffffff001fffffffffc001fe7ff
  | 3, 0 => 0xe03e07019831be0fe07e7f9ffffffffffffff83f81f9800000007ffffc00fffff801fe380001c0660c6f80001f87e71e39c0f1e30dc00ffff9fe7bff001ff800f80700019c675fffffffe003ffff0007fffffff00000000f8000001fe007
  | 3, 1 => 0x1e3ff8f1e30df00f1e79fe7b80f81c07f0c7f83f81f9fe71fc1fffffffff1f01f819ffc7e06c3f66a3ec00001e679e1981b0fdfb8ff1ccd9677fffff001ff800f83fc0019c7fd000000000000000000001fff80001fffffc03ffffff87ff
  | 3, 2 => 0x1fc1f800000e00000001800380f80000000000000000000ffffff0e1cfff000007fe19c7f07e3f80f3807c00006018fffff800003ff000007f801c6606c3366a2ec73365ffe771e39c0f1e30dc00f1e79de7bff001ff800f83fc001fe7ff
  | 3, 3 => 0xe1c63f0e1cf23ff000060187ff001ff800f8380001fe7ffe03e0701fff1fe0fe07e7f9fffffe00000c7c00001ff807fffffffffffff000000000038718fc3873c8ffc38600060fffff80000000fffffe7600078e703c78c373fffffe779e
  | 3, 4 => 0x1e39c0f1e30dc00f1e00000380f81c07f0c7f83f81f9fe7fffffffffffffff0007f8003e6fedf37faefc733659de75000007fffff23fffff801fe780001ff800c03fc000007f81f8007fe000e0ff0007f9ffc00001fffffc7fffffe007ff
  | 3, 5 => 0xfffffffffffff00cc0667997e6fedf37faefff3fe5fdff7000007ffffc00ffffffffffc0000000000003ffffe007f8ffc1fffe03fe0ff0007f9fffffffe000002ec00001ff80500000001e0000fffff801e03fffffffffffff80001f87e7
  | 3, 6 => 0xe03e0701fc31fe0ffffe7f9fffffffffff003ffffe007f800000701fc31f00000001f9f8700dc3862c8ffc304188611e0000f0000c000000001e6380f81c07ffc7f83ffff9fe71981b0cc028a01c01901004000e700078c07003c7801000
  | 3, 7 => 0x7ffffcbbfffff801ff478e703c7ff37003fffe779e00000001ffc00fffff80000380f81fffffc7f83f81f9fe7000007ffffc00fffff807fe3ff0003f000383fc001fe7ff000007fe00000fffff8000006607e3366f2ec7337f9de75
  | 3, 8 => 0xfe03ce000000000060000000066006c733659de75fffff8f1e3000ffffffffe60780000000000000001e6786fe0007fe003c0ff0007f9ffc00e01c07f007f83f81f9fe7000007ffffc00ffcd9001fe07f07e3f8003807c07e06018
  | 3, 9 => 0xfffffffffffff00000000063ffffe00000ffc00001fffff000007ffffc001cfdf001fe3ffffe00000000733659d8001fc1f8fe03ce01f01f819ffc00001fffff003ffffe007ff000007fe00000ff000001fe000001fc7fc003ffffe007f8
  | 3, 10 => 0x1fc1f8fe03ce01f01fffe07c6606dfffffffc733659dfffe1c63f0e00320ff0e1862187fffffffff0ffc00000000001fc1f8fe03ce0000000000007f07e3f80f3807fffe07818000000fe03c00fffff80006380f81c07f0c7f8ff9bfbfef
  | 3, 11 => 0x3ff801fc01f00fff8060000018e0007300c0038600800ffc007fe003e0ff0007f9e780006c0066a06c0336599e651fb9f00000000fffffffe00000001fffffffc00000007ffe1c63f0f9cf3bffce1e679940000033000003ffffe00670
  | 3, 12 => 0xffc000cc000a0ff0007f99d478e703ff8f3f003c79e779effc007fffffe0ff0007f9ffc7f07ffffff383ffffe067f8000000fe03c001f01f800063ffffe3f80fffc7c07fff81ffffff80000000ffffffe60007e07c3f66e3ec7337d9fe7d
  | 3, 13 => 0xfffff80000344fffffffe00b99f93cc995d1380c806018200380001e001c00000000000000003c7ec06c03f7999ffd003ff8000001f00000006003ffffffffffffc00000007ff1981b0cd9a8001ccd96779c3ff06c00000003ff365ff800
  | 3, 14 => 0xfffffffffffff00fff80600000ffe007ff07c0000000000198180cd820b81cc186759d400001cc995d10000000018a198007fe000a0ff000671ff7ffffe0000000073f7dff800fffff8cd9a800ffffffff9c06606c00000003ffffe00000
  | 3, 15 => 0xffc007fe003e0ffffffffffc0000000000003fc001fe7ffffc007fe003e0ff0007fffffffffe00000003fffffff800ffc007fe003e0ff0007e1ffffff81fffffffc0000000000fffff8cd9abff1ccd97ff9dc6606c000002ec000019d805
  | 4, 0 => 0x7ffffcdcfffff801ffbffffe00000003ff365ff8001fb9f000000001cfdf7fe003ff001ffffff8000000000001fc1fffffffff00000019fffffffe00000003fffffe7000000000019801b00cc066600000001ffffffffffffe007f8
  | 4, 1 => 0xe03e0701fc31f00cc06660007e07c3f00e3807007c06018ffc1b00000000fffffffe0000007e0000f0000007e00000e03e0701fc31f00fc07e7f9c6606c3366a2ec73f7d9de75ffc007fe003e0ff0007f9ffc780003c00030003c79e779e
  | 4, 2 => 0xf1e0000007f07e00000383ffffffffff1fc1f800000001f01f81800078e7c3c7ee37c03f7de7f9e1e39c7fffffff00f1e79dffc000003c78c370000000079efffff80000000fffe07fe003ffffe0000000383ff9ff800
  | 4, 3 => 0x7ffffc00fff1e001fe3ffffffff8cff00000000000e03e0701fc31fe0fe07e7fffffffe00000383fffffff800ffffffffffc000000000000399f93cc995d138cc9a62000e03e0701fc31fe0ffe7e7f9fffffffffffffc0000006000
  | 4, 4 => 0xfffffffe00000fffffffffe078ff23c79d37003cfbe779efffff800003ffffffffffffc00ffe007ff07c03ffe00000000007ffe3000fffff801fe060e603078827003c61e5796fffffff1ff3df0000000000380f81c07f0c7f83f81e17e6
  | 4, 5 => 0xe63e473065344e032618862b8718fc3873c8ffc38618800ffc007fe003e0ff0007f9fe000001fffff2ec00000007fde03e0701fc31f00cc000198000000000000007c07e06018ffc007fe003e0ff0007f99d7ff001ffffff83ffffe007f8
  | 4, 6 => 0xffffffffffc00fffffffe0006606c3366a2ec733659dffffffe0701fc31ffffe07fff9f80f81cc995c138cc9a6018ae03e0701fc31fe0fe07fff9c6606c330002ec700019de75fe7e4ff2657c4e3326f99e7be6fedfffffefc0000000000
  | 4, 7 => 0x39f001fb81f00fdf00600380f81c0780c7383f81f9fe7fffff800003ff00fffffe01c00001fffffd13ffffe007fa0000070e1cf230000000018478e703c78c373ffffffffff000000000000000f1e79de7b80f81ffffffff83f81f9fff
  | 4, 8 => 0x7fe01c6606c3366a2ec7f37f9fe7d1981b0cd9a8bb1ccd9000003fff81ffff0ffffc001fe7ff000007ffffc00e0fe0001f806706e33e6b2ec7f3679de75e67e4ffffffff00000189ffc00000000000000000000000
  | 4, 9 => 0xfffff800003ff000007fe00380f81ffff0c7ffff81f9fff003ff801ffc1f00fff806003ffffe3f80fffc00001ff81fe03e0701fc31fe0000001f8380f81c07f0c7f83ff9fffffffffff01fc31fe0fe07e7f9fff001f3000e83fc001fe7f7
  | 4, 10 => 0x1fff80fffc3f1ffff80600000001c07f0003ffffe00000e03e0701fc31fe0fe07e7e1bff001ff800f83fc001fe7e7fffff801ffc1ffffffffe00387181c3870c8ffc38018861ffc007fe003e0e00007e1f9c0000000000003ffffffffff
  | 4, 11 => 0xffc03ffe00fe0ff001ff9fffe606df366aeeff3365fdff7ffffff32657ff000007fe63f80f800078007383f81f9f861e39f8f1e3cdc00f1ff9de78000003366a003ffffe00000000000fe03ce0ffffffffffc00f920019501000c9a00000
  | 4, 12 => 0xe1c63f001c303ff0e18621840000030608003ffffe00610000007fe003e000000001ffff8001c0000c0380001fe7e70000000000000ffffffe7fff80f81c07f0c7f83c01f97e719bff8cdffcbf1cfffe779d7ff001ff80ff83fc001fe7ff
  | 4, 13 => 0xe67e4f3265744e3326800623ffffe33000283fffffffe75e03e0701fc31fe0fe07e799780f93c07f5c7f83f9bf9fe7000007fffff1f00000001ffc6606c337ff2fc733659de7500380701fc01ce0fe0785f9bffffffffffffc7c07e06018
  | 4, 14 => 0x198007ffffca0fffffe71ff4780003c00030003c79e679efe3fc7fffffdf00000000003ffffffffffffc00001ff807fffff800003ff000000000000000000000003fffffff80000000000003ff0000000001f80f81c07f0c7f83301f9fe7
  | 4, 15 => 0x1e39c0fdfb8dc1cfdf79dffbffff1ffffcfffffff9fffff000007ffffc0000f1e001e607ee7c3366a2ec73f7dffe75e03e00019801be0fe07e7997ffffe3366a2ec00000000001981b7ff9a8bbffcd9677ff7e6fec3366a2eff3fe5fde75
  | 5, 0 => 0xfff9c7fe003e0fff1e7fdfffff06dffe6afec0000000000fff9c7ffe33fc00000000003e6fedc07f0c7ff3fe5fdfe7fff9c7ffffffcfffffffdffff8ff1fc7fcf7f83f81f9fe7fffff8fdfb8fffffffffffffffffffffffffc03c79e7000
  | 5, 1 => 0xfffffffffffff1cfdf7ffffc78e71fffff37003c79e779e000007f1ff000e0ffe001fe3ffffffffffffc03c01e1786e1c6380000000ff0e1862003ffffe3c78c37003c79e779ee67e4f326574400000000003e0fe1f07f8e7f83fe1fdff7
  | 5, 2 => 0xe03e07f1ff31fe0ffe7e7ffc00001ffe6a003ff364007f8fffff8f1e30dcfffffffe00018e100c18411000c186218a1e39c7ffe30dcfff1e79dffbff06dffffffefffffffffff000007fe0000000000000003ffffffffffffffffff9dffd
  | 5, 3 => 0x1981b7ffffcbb00000000003ffffffff8cff3fffffffffffffffffffc3ffffffffffffc00001c3873003fc38600060e000000000000e00007e0003ff001fffff003ffffffe7f8fff9f7fffbbfffffdf7ffffc78e71fffff3700000000000
  | 5, 4 => 0xffffffffffcbbffffffffff7fffffffffffffffffffffe7fffffffffffffffffffffffffeffdff7feffff3ffdffffffff807ffe03fcfff007fdffc78e71fffff373ffffe007f81fb9f0fdfb8ff1ccd96779d7ffffffffffffff3fe5fdff7
  | 5, 5 => 0xffc1b0cd9a8bbffcd97ff9d7f8ff1ffffff7fffffffffff00000701fc01be0fe0667f97ff001ff800f8000001e679effc187ff823f8ffc187fdfffffffffffff373fffffffffefe3fc0f1e30dce0ffe7ffe7bffffe0066006ffffffffe65
  | 5, 6 => 0xffffffff9abfbfffffffffffffffff37faefffffffffff7fffffffffffffffcd97fffff8718fc3873c8c00000000001e0007ffffcc0ffffff99ffbffffffffffffc03c7800798fffff8cd9a8bbfffffffe00078e71fc7fc37383ff9e77fe
  | 5, 7 => 0xfff9c7ffe33fcff0007f9fff80f81f37fac7ff3fe5f9ff71e39c00000000ffffff9c003ffffe30608263fffffffe14fffffffffffffe0ffe7fffffffe7000000003ffc79ff000000007cdfe800fcff9001fc000001c000000380000007e0
  | 5, 8 => 0xe640073200340e300018862bffe71fff8cff003c79e779e003807ffffc1cffffff85ff80600c0306208c7030418861000007fffc000fffe0001fe3e6fedfffffeffffffffdffffffffffffffffffffffff9d7ffffffffffffffffffe77fe
  | 5, 9 => 0xfffe07ffffffffffffffffffff001fff8cf83ffc79fe7fffffe07fffc3ff00000000003ff06dffe6afeffc001fe7fffe3fc7f1ff3df00f1e79de786606dfffff2efffffe007f8ffc000f0000c0ff0007f9e7bfffffffffffffffc79ff7ff
  | 5, 10 => 0x1fb9f0f1e30dc1cfdf7ffe7b80181c0070c0f8038018861fffe07fffc3ffe0fe07e7f9fffffffffffffc700019c675180187ffffc98fffffe15ff3ffffffffffffc03061856141e39c7ffffc00ffffff9dfe3ffffffffffffc733659d800
  | 5, 11 => 0xffc0000000000fffffff8003ffffffffffffffffffffff81fb9f7ffffcfffffffffffffe6fedf37faeff83f81f9fe7fffffffffffffffffffe7fff99f92000000038cc9a62000000007ffffc001ccd90019c000001cc9950038cc9a00188
  | 5, 12 => 0xffc007ff9abe0ffcd97f9fffffffffc7fcf7ffffffffffffe3fc7f1ff3df00000000003f8ff1c07f0c7f83ff9fffe7ffc1b7ff9abfb1ccd96779d7e6f81f37f0efff3f81fdff7fffff8cd9a8bb1ccd96779d7ffffffffffffffff81fffff
  | 5, 13 => 0xfffff801e001cffffffffe1bff001ffff0f83fff81fe7ff000007ffe3000fff1e001fe3fffedffffaffffffe5ffffffffff8f1e30dc00000000003ff001ff800003fc001fe7f8ffc000000000000000000003ffe703c78c373ffc79ff79e
  | 5, 14 => 0x1981b7ffffcbb1ccd96779d7fffffffffffffffffffff9e1e0007fe000c0ff000799ffbffffffffffffc7336400670ffffffffffffffffffff9fffffffffffffc7fffffffffff1981b7cdfe8bbfcff9677fd400001c07f00000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeabe9755fc3ffe8fe07e7f9dfa400fd2a0fb5b5529fe7ffea900754a83ede85407e1f9ffffff2ad5f04bfffffffab895656fffffc00fffffab9fe1fa6a4fd6e0ffdb7729fffff6a900354a83ed685407e1f9fffffffffffffe4aad751d47
  | 0, 1 => 0x5e1002f0a02cc4550a799e78e62ec7366a6ecf33659de7500000000000006d54a2b8ae3fa401fd2a0fb7b5529fe7ff6a9a9355b83ff68dc07e7f9e0595b0291f002488d600000bdeffcab57c12fffffefeae2f7bff2ad5f04bfffffbfab8
  | 0, 2 => 0xfffffcab57c1292ab5d4600000000d52a0fb400000005476a9a9000003ff0000054601c55bfe2ad5f0485eafe07818ea9a9755b83ffe8dc07e7f9faafa5d57f0fffa3f81f9fe7398bb1cd9a9bb3ccd96779d65595b2ad5f003ffffeae2b8
  | 0, 3 => 0xffd007fea83edff54a7f9fffaafa5d57f0fffa3f81f9fe7a1c63d0e1cd23ba0e18621857858ebc2d3b39156afe6f9e288a9145981bb28cc06679965595bfffff003ffffeae7f8ffd007fea83edff54a7f9ffd78e70bc78cb7117c79e779e
  | 0, 4 => 0x6d54a2b8ae3ff401ffaa0fb7fd529fe7ffeabe9755fc3ffe8fe07e7f9e5595bfffff0024aad600540fffffcab57c12fffffffeae319d138c9959130cc9a6218affd007fea83ed9200054151c00bfe0055f04802ad601800
  | 0, 5 => 0xffd007fea83edff54a7f9fffaafa5d57f0fffa3f81f9fe7fffe97fffc3fffffea7ffffca22a4516606eca330199e6595656fffffc00fffffab9fe3aafa50055004ba3f81f9aa0fffffffffffff92ab5d4751faafa5d57f0ffe02a8151d47
  | 0, 6 => 0xffd004aa00000ff54a7f8ae3ff6a5ffee0fffff729fffff7ebbd3f5fb3ff6dfde7ffffdfe6ecff6eaffdf776dfffffffdbb7ffbabffffddb7ffffd78e70bc78cb7117c79e779e4a388251e02dc40f00785e1855ba42ad500485eaa807818
  | 0, 7 => 0x398bb1cd9a9bb3ccd96779d5aaea4d57e0ffda3f01f9fe7fffffcab57c12fffffffeae0e62ec7366a6ecf33659de75fffffffffffff92ab5d4751fff401ffaa0fb7fd529fe7ff00000354a83ed6d54a2b9ffd78e70bc78cb7117c79e779e
  | 0, 8 => 0xffd007fea83edff54a7f9ffcb32b659e656ecaf31b9be6d154168aa03c001701f81806178e70bc78cb7117c79e779effd007fea83edff54a7f9ffdfe400ff2a0fb5f5529fe7ffffd004aa00000ff54a7f8ae178e70bc78cb7117c79e779e
  | 0, 9 => 0x398bb1cd9a9bb3ccd96779d7ffffffffffffe4aad751d475e3882f1e02dc45f0a79de785505affaaffb45c07e0655f95656fffffc0092ab5801501fe6ecff6eaffdf776dfffffbdefffffffdbbfffffeffff4e6912733356a4f19b39c675
  | 0, 10 => 0xbdefffffffdbbfffffeffff65595bfffff003ffffeae7f8398001cc881a93c4486719d400bfe0055f049b7ffeafab8eabe940154012e8fe07e6a83aae21d57a0ff7a3d01f97e75e39c2f1e32dc45f1e79de7978e70bc78cb7117c79e779e
  | 0, 11 => 0xfffffffffffff92ab5d4751c60260306082601306185614398bb29932a563ccd9676cc978660bc688b7117469e779e00000354a83ed6d54a2b9fffaa45bd52affb7a1557f87e7388b91c59a1bb2ccd86779d605bff02d5f04a4aad601800
  | 0, 12 => 0xea9a9755b83ffe8dc07e7f9fff401ffaa0fb7fd529fe7ff80240755fc000e8fe02a1f81aa6a4d52a00480000151d40fffffffffffffffffffffffdaa6a4d52a0ffc0000151d47398bb1cd9a9bb3ccd96779d7fffffffffffff5fefff7fdf
  | 0, 13 => 0x95656caa47c009723f818060e62ec2244a048f33659da30fffffffffffff92ab5d4751e5595bfffff003ffffeae7f800000354a83ed0000000151cd28d4bc78c48d17c78b6f99febe97f5fc3ffedfea7ffffffffff2ad5f04bfffffffab8
  | 0, 14 => 0x80240755fc000e8fe02a1f825595b2ad5ffb7ffffeae2bf398bb1cd9a9bb519934cf3365595b2ad5f003ffffeae2b8fffffffffffff92ab5d4751ffffff2ad5f04bfffffffab8eabe9755fc3ffe8fe07e7f9faa401d52a0fb7b5529fe7ff
  | 0, 15 => 0xfb9007dca83edfc5487f1fdd78620bc680b7117429e779e002ff80157c1200ab5806001faef4fd7ecffdb7f79fffff398bb1cd9a9bb3ccd96779d45505a2a80f0005c07e06018398bb1cd9a9bb3ccd96779d528e2094780b7117c29e779e
  | 1, 0 => 0xfffffcab57c12faff5fe6a83faff5fd7fcfffb7ff9fffff154168aa03c007a555aa0a8178e70bc78cb70a295149526002ffb55fffff00ab580751d2de2a96f83b714bc07e1786398bb1cd9a9bb14c9965795470a70bc78c26117c79a779c
  | 1, 1 => 0x6ab5680157fed00ab5d4001ce62ec7366a6ecf33659de755e39c1a54b13145f1e79cb666136330e192621b0e385614eabe9755fc3ffe8fe07e7f9f5dd5bae99f9135ccfe6619a398a91cd981bb3ccc86779d7ff401ffaa0fb64800150547
  | 1, 2 => 0x388a91c5981bb2ccc86779d4e62ec7366a6ecf33659de75fffffcab57c1292ab5d46003fffffffffffff5fefff7fdfeabe9755fc3ff85aaa55f57ce62a4736606ecf33219de75eabe9755fc3ffe8fe07e7f9ffffa52ad5004bfffa9ffab8
  | 1, 3 => 0xffdbb7ffbabffffddb7ffffc00bfe0055f049b7ffeafab8a1effd0f5fd33baaf586618719d138c9959130cc9a6218a002ffb55fffff00ab580751e552a5ffaa004bfd528afff85e39c2f1e32dc45f1e79de79ff6fe2a80fffc5c07f5781f
  | 1, 4 => 0xffffffffffffffaff5fe7f9ffffffffffffffffffffffff7bbbb3ddfabff7cfd97f7fdd78400bc280b3115429e679e531121cd9aa443ccd93319cbaafa5d57f0fffa3f81f9fe77e9b93f5ba3ff6ddda7ffffdaa6a400000ffdb5529ffabf
  | 1, 5 => 0x398bb1cd9a9bb3ccd96779d601bff00d5f04a0aad601800fffffffffffffffffffffffe55bfffffff04bffffeafff80025680157c0000ab5800002f7bff7bf7f6effffffbfefd110121cd9a8003ccd92319c25595bbefdf003ffffeae7b8
  | 1, 6 => 0x3dcbb1ef9a9bb3fcdb67f9f45505a2a80f0015c47e260983dcbf9ef9bdbb3fcdfe7f9f60510b02813002480860000095656ffffffedfffffab9ffc5505a2a80f0005807604010fffffffffffffffffffffffe8700143820486e810018061
  | 1, 7 => 0x142142f1e300045f1e299e63fffffffffffffffffffffff288a9145981bb28cc0667997fffff2ad5f04bfffffffab8fffe97fffc3fffffea7ffffd78ffebc7dfb7917effe7f9e5e3142f1e32cc45f1e799e7bffffffffffffe4aad751d47
  | 1, 8 => 0x5e1142f0a32cc4551e799e7b19d018c9909130cc886218a6a9a9000002de0000054601b095030081191208082400025e39c2f1e32dc45f1e79de79feefcff7eeffdf7f7dffffffffffffffffffffffffffffce62ec7366a6ecf33659de75
  | 1, 9 => 0xfffffffffffffffffffffffc54858ff7ee001f7f7cae7f85e39c3f5eb3fd45f1e79df7faafa5d57f0ffea3b81d9f67fffffcab57ffffffffffeafc5505a2a80f001fd57eae2b811012089128003ccd92308c3fffffffffffffffffffffff
  | 1, 10 => 0x154000aa000001700a01806000000512206a4000000044595656defdfc00fffffab9be3aafa5d57f0fffa3f81f9fe76a9a9000000120000054600000bfe0055f04802ad60180095656fffffc00fffffab9fe3aafa5d57f0fff03e81f1fc7
  | 1, 11 => 0x4a188000002dc0000050401800bfe0055f04802ad601800154168aa03c001701f818063fffffffffffffffffffffff8024040154000e8fe02a0a825595bffffffb7ffffeae7ffeabfff55fffffe8ff5fe7f9c00ba40055004802a8001800
  | 1, 12 => 0xffffffffffc12fffffffffe3aafa5d57f0fffa3f81f9fe7fe9007f4a83eded54a7f9fffffd5bffffffb7ffffffe7ff954007fea8000ff54a2b9fe3fffffffffffffffffffffffffd007fea83edff54a7f9ffdfaef4bc78cffd17c79f7f9f
  | 1, 13 => 0xeab40755fc3ede8fe07e1f9daaea4d57e0ffca3b01d9f67002ff80157c1200ab5806003ffffffffffffe4aad751d476abff80157fff00ab5d4601faa401d52a0fb600001505475f79eafbe3edc57f1ff9de78500502800c0001407806018
  | 1, 14 => 0x6a9a9000003ff0000054601e5595bfffff003ffffeae7f8398bb08912812108914460000000000000001b5528ae2b8fff9c7ffeb3fdfff5e7fdffe5595bfffff003ffffeae7f895656efbf7c00fffffab9ee3fffff7bf7f6effffffffefd
  | 1, 15 => 0x5e1002f0a02cc4550a799e78f6afcff7ee6edf7f7dbfffdffffffffffffffaff5fe7f9faafa5d57f0ffea3b81d9f67ffd007fea83edff54a7f9ffffffff2ad5f04bfffffffab8fffffffffffffffffffffffd78ff4bc7dcb7917ef9e7f9e
  | 2, 0 => 0xeabe9755fc012e8fe07e7f80f72fe7be6f6ecff37f9fe7dfbbfb48956812fcff97f6ac3aafa5d57f0fffa3f81f9fe76a9a9000003ff0000054601fffffffffffffffffffffffffffffefbf7edeffffffffef978e702850c04117c79e7298
  | 2, 1 => 0x156568aa47c001723f8180617de7abef8fb715fc7fe779e6a9a9000003ff0000054601faa6a5d52a0fffa1501f9fe795656fffffc00fffffab9fe3aafa5d57f0fffb7fa9fffff0000000000000685402a0a8011012088050000c01a02008
  | 2, 2 => 0x2c4482308c0a22a4516606eca330199e6595656fffffc00fffffab9fe3fffff2ad5f04bfffffffab8fffffffffffffffffffffffe8718f4387348ee8386188617fbbf3fdfbbff55f9f7dff7faafa5d57f0fffa3f81f9fe7
  | 2, 3 => 0xfffffffffffff92ab5d4751faafa5d57f0fffa3f81f9fe780440c02044008202080000319d138c9959130cc9a6218afffffcab57c12d7fbffdea63fe401ff2a0fb7f5529fe7ff154168aa03c001701f818060e62ec7366a6edf776dbfefd
  | 2, 4 => 0x954004aa00000ff54a2b8ae3aafa5d57f0fffa3f81f9fe739aff9cddfdbb3cefde779d65515b2a81f0025c0fe06018000bb001128120089100600308d018419091300c8060182ffffffffffc12fffffffffe000000000000000000000000
  | 2, 5 => 0x7f9003fca83ed5550a7d9f7ffffffffffffffffffffffff80644c02454008222480000319d138c9959130cc9a6218ac6744e3265644c332698862800000d52a0fb4000000054742100000002440000010000bffd5bffffffb7ffffffe7ff
  | 2, 6 => 0x140280a00c0012001800003ff401ffaa0fb7fd529fe7fffeb9c7f5eb3fdedf5e7fdffd78e70bc78cb7117c79e779efffffcab57c12fffffffeae20110300811002a818208020288a9145981bb28cc0667995fee70ff7acff5f7d79ff7ff
  | 2, 7 => 0x2ff80157c1200ab58060025595bfffff003ffffeae7f800000354a83ed0000000151ffffff2ad5f04bfffffffab8fffffcab57c12fffffffeae3fffffbefdfb7bffffffffbe002ff80157c1200ab5806000a2aa4d57e06eda3f01b9fe5
  | 2, 8 => 0xe62ec7366a6ecf33659de75bdefffffffc12fffffefffe3faff52855c04bb7ff9ffab895656fffffc00fffffab9fe2f7bff7bf7f6eefbbf79de757ebbd2f1e33ff45f1e7dfe7fabfa7d5ff1fffabf83f9fe7
  | 2, 9 => 0x41102088223ffffffffffffe4aad751d47fffffffffffffbeefdf77ddce62ec7366a6ec4224511c4595656fffffc00fffffab9fe25595bfffff003ffffeae7f85e39c2f1e32dc45f1e79de7800000d52a00000000000540
  | 2, 10 => 0xfffffcab57c12fffffffeae3fffff2ad5f04bfffffffab8fffffffffffffffffffffffe5595bfffff003ffffeae7f85e3ffaf1f7ede45fbff9fe7a55bff2ad5f04bffffeafab8fffffcab57ffffffffffeafd78e70bc78cb7117c79e779e
  | 2, 11 => 0x95656defdfc00fffffab9be0a22a4516606eca330199e65ffffffffffc12fffffffffe000000d52a0fb4000000054795656fffffc00fffffab9fe3ff401ffaa0fb7fd529fe7ff208210000012300000042007ff45bffaaffb7fd57ffe7ff
  | 2, 12 => 0x5e3ffaf1f7ede45fbff9fe78e62ec7366a6ecf33659de75a1c42d0e1cd21ba0e18601865595b2ad5f003ffffeae2b8002fd0015701200ab4006000e62ec7366a6edf776dbfefd398bb1cd9a9bb3ccd96779d7ff401ffaa0fb7fd529fe7ff
  | 2, 13 => 0xffd007fea83edff54a7f9ffce62ec7366a6ece334599e657fbbf3fdfbbff10a9554751c0000000000000a0100080205e39c2f1e32dc00a1450541a5595bbefdf003ffffeae7b895656fffffc00fffffab9fe0f72fe7be6f6ecfb3779de75
  | 2, 14 => 0x3dcbf9ef9bdbb3fcdfe7f9f77df7bfffffb73fffffef7feeaba9755f83ffe8fc07e7f9ffffff2ad5f04bfffffffab8ea9a9755b83ffa8cc0767d9d78620bc280b7115429e779efffffffffffff92ab5d4751fffffffffffffe4aad751d47
  | 2, 15 => 0x5e1002f0a02cc4550a799e7bff503ffab1fb7fd5abfe7fffbbfb7ddfebff90ab154751c550482a80a0005c06c0601895656fffffc00fffffab9fe3aafa5d57f0fffa3f81f9fe7ffdbb7ffbabffffddb7fffffff401ffaa0fb7fd529fe7ff
  | 3, 0 => 0xeabe9755fc3ffe8fe07e7f9ffffffffffffffebfd7f9fe795656fffffc00fffffab9fe3aa6a5d56e0fffa3701f9fe75e39c2f1e32dc45f1e79de7bff401ffaa0fb6f9121dc777ffda97fea83ffff54a7ffffdaa40000000fb40000150007
  | 3, 1 => 0x5e3bd2f1e32de45f1e79fe7bfffffffffffffebfd7f9fe715416bfeabfed1701f81957dfe6ecff6eaffd5766df7fdf398bb3ddbabff3ccd9677ddfff401ffaa0fb7fd529fe7ff000000000000000000000003ffd5bffffffb7ffffffe7ff
  | 3, 2 => 0x3aafa50055004a02a81518006a9a9104083ff0000054611c5505a2a80f0005c07e060186a9a9000003ff0000054601ce62ec7366a6ecf33659de75df7deefbf7edcd7fbff9de7bffd5bffffffb7ffffffe7ff
  | 3, 3 => 0xa1c63d0e1cd23ba0e1862187ff401ffaa0fb7fd529fe7ffeabe9755fc3ffe8fe07e7f9daa6a400000ffc0000151807fffffffffffff92ab5d4751e8718f4387348ee838618861fffffcab57c12fffffffeae37df7bbefdfb73fffffef7be
  | 3, 4 => 0x5e39c2f1e32dc45f1e79de7baafa5d57f0fffa3f81f9fe7ffffffffffffffffffffffffeefedf77faffef3be5ddf7795656fffffd21fffffab9fe7ff401ffaa0fb7fd529fe7ffffd007fea83edff54a7f9ffe5595bffffffb7ffffeae7ff
  | 3, 5 => 0xfffffffffffffbaef5f67d9feefedf77faffff3fe5fdff795656fffffc00fffffab9fe00000000000001b5528ae2b8ffd16ffeabfedff55fff9ffdaa6a4000006ec000015180595656efbf7c00fffffab9ee3fffffffffffffebfd7f9fe7
  | 3, 6 => 0xeabe9755fc3ffe8fe07e7f9fffffffffff04bfffffffff800000354a83ed0000000151e8708d4386248ee8304188615e1002f0a02cc4550a799e7baafffd57fffffa3fd7f9fe711012088028001401901004000a700050c0400285001000
  | 3, 7 => 0x95656fffffda9fffffab9ff578f7abc7dfb7117effe779e95656cab57c00fffffab8ae3fffffffffffffebfd7f9fe795656fffffc00fffffab9fe3ff401ffaa0fb7fd529fe7ff95656fffffc00fffffab9fe0e62fe7366f6ecf33779de75
  | 3, 8 => 0xa22a4516606ecb33219de75fffffefbf7c12ffffffffee178400bc280b3115429e679effd007fea83edff54a7f9fffaafa5d57f0fffa3f81f9fe795656fffffc00fffffab9fe05505a2a80f0005c07e06018
  | 3, 9 => 0xfffffffffffff92ab5d4751daa6a400000ffc000015180795656fffffc00fffffab9fe3fffff2ad5f04afbbf7dda30154168aa03c001701f8180625595bfffff003ffffeae7f895656fffffc00fffffab9fe25595bfffff003ffffeae7f8
  | 3, 10 => 0x154168aa03c001701f818060e62ecf76eaffcf33659df77a1c63d0e1cd23ba0e1862187ffffffffffffe4aad751d47154168aa03c00120158000005505a2a80f0005c07e0601895656cab57c00fffffab8ae3aafa5d57f0fffa7f89fbfef
  | 3, 11 => 0x2ff80157c1200ab58060000018e000530080028600800ffd007fea83edff54a7f9ffca22ec5166a6eca334599e65fffffcab57c12fffffffeae000000d52a0fb40000000547a9cebd4f9cdbbbace1e679965595b7bf7f003ffffeae6f8
  | 3, 12 => 0xffd005ee881a9ff54a7f9bf578e70bc78cb7117c79e779efff56ffffffedfffffff9ffe5595bfffff003ffffeae7f8154168aa03c001701f818061ff6fe2a80fffc5c07f5781ffffffcab57c12fffffffeae0f62fc7b66e6ecf737d9fe7d
  | 3, 13 => 0xfffffcab57e56fffffffeaeb19d138c99591308c92601824a388251e02dc00a00505418f2af4fd7ec6edb7f79bfffd000a90000001200000006003ffffffffffffe4aad751d47398bb1cd9a8123ccd96779c3ff6ed2ac4a04bff76dffab8
  | 3, 14 => 0xfffffffffffff92ab5d4751c00bfe0055f04802ad601800398981cd8a1b93cc586759d400000840809100000000102bdc007fea81a9ff54a6f9ff7fffff2ad5f04bfffffffab8fffffdefdfc12ffffffffbe2f7bff2ad5f04bfffffbfab8
  | 3, 15 => 0xffd007fea83edff54a7f9ffc0000000000001b5528ae2b8ffd007fea83edff54a7f9ffffffff2ad5f04bfffffffab8ffd007fea83edff54a7f9fffffffffffffffe4aad751d477b9bb1cd9abff3ccd97779dca22a4000006ec0000111805
  | 4, 0 => 0x95656fffffeccfffffab9ffbfffff2ad5f04bfffffffab87fbbf0a9538127dfdf7feae3ffd5bffffffb64aad75054700000354a83ed0000000151ffffff2ad5f04bfffffffab8288a9145981bb28cc06679965595bffffffb7ffffeae7ff
  | 4, 1 => 0xeabe9755fc3ffa8ee0767d9c540582a00e0005407c06018fffffcab57c12fffffffeae00005a0000f0000005600000eabe9755fc3ffe8fe07e7f9cf6afc7b76e6edf7f7dbfefdffd007fea83edff54a7f9ffd78400bc280b3115429e679e
  | 4, 2 => 0x142140a14300045f1e298a600000000000001b5528ae2b8154168aa03c001701f81806178efcbc7ceb7917e7de7f9e5e39c3f5eb3fd45f1e79df7c0000094280b300000000506fffffcab57c12fffffffeae3fffff2ad5f04bfffffffab8
  | 4, 3 => 0x95656fffffc00fffffab9fe3ffffffffffffe4aad751d47eabe9755fc3ffe8fe07e7f9ffffff2ad5f04bfffffffab8ffffffffffc1292ab5d4750319d138c9959130cc9a6218afebfd7f5ff3ffedffe7fffffffffffffffffe4aad751d47
  | 4, 4 => 0xffffffffffc12fffffffffe178f72bc79db7117cfbe779e6a9a9000003ff6d54a7feafc00bfe0055f04802ad60180095656fffffc00fffffab9fe168e60b4788b7113c61e5796fffffffffffff92ab5d4751faafa5d57f0fffa3f81f9fe7
  | 4, 5 => 0xc634463065244c132618862a8718f4387348ee838618861ffd007fea83edff54a7f9ffc00000d52a06a40000000545eabe9755fc3ffa8ee0767d9c00000000000001402806018ffd007fea83edff54a7f9fffffd5bffffffb7ffffffe7ff
  | 4, 6 => 0xffffffffffc12fffffffffe0e62ec7366a6ecf33659de75fffe97fffc3fffffea7fffff19d138c9959130cc9a6218aeabe9755fc3ffe8fe07e7f9ce62a4732206ecf11219de75de744ef2e56ccc772ef99e7bffffffffffffe4aad751d47
  | 4, 7 => 0x2bf0015381200a95006003aafa5d57f0fffa3f81f9fe76a9a9000003ff0000054601e5595bfffff913ffffeae7fa00000104081210000000010578e70bc78cb71b7d79ef7be00000000000004550a298a63aafa5d57f0fffa3f81f9fe7
  | 4, 8 => 0xe62ec7366a6ecf736d9fe7d398bb1cd9a9bb3ccd96779d7fffa5ffff0ffffffa9fffff95656fffffc00faff5aa1f80e72ee73e6b6ecfb3679de7542100354a83ed0000010151e5595b2ad5f0024aad600000
  | 4, 9 => 0x6a9a9000003ff0000054601ffffa5ffff0ffffffa9fffff002ff80157c1200ab5806001aa6a400000ffc0000151807eabe9755fc3ffe8fe07e7f9faafa5d57f0fffb7fa9fffffffffffffffffffaff5fe7f9fff401ffaa0fb7fd529fe7ff
  | 4, 10 => 0x16ff80b57c1212ab58060025595bfffff003ffffeae7f8eabe9755fc3ffe8fe07e7f9fff401ffaa0fb7fd529fe7fffffffcab57c12fffffffeae2871854387048ee838018861ffd007fea83edfa5407e1f9c0000000000001b5528ae2b8
  | 4, 11 => 0xffd02ffea8fedff54bff9fffee6edf76eaffff3765fdff76a9a9210203ff0000054641faafa5947d0b7ba3f81f9fa65e39eaf1e3edc45f1ff9de7a5595b7bf7f003ffffeae6f800000000000006d54a2b8ae000912001150000089200000
  | 4, 12 => 0xa1c63d0e1cd23ba0e18621865595b3af5f003ffffeae6b800000354a83ed0000000151ffa401fd2a0fb7b5529fe7ff00000000000006d54a2b8ae3aafa5d57f0fffa3f81f9fe739aff9cddfdbb3cefde779d7ff401ffaa0fb7fd529fe7ff
  | 4, 13 => 0xc6744e3265644c332698862bfffff7bf7f6effffffffefdeabe9755fc3ffe8fe07e7f9faafb7d57f5fffa3f93f9fe700000354a83ed0000000151ce62ec7366a6ecf33659de75ca3c8755fc2dce8fe07a5f9bffffffffffffe5eaff57d5f
  | 4, 14 => 0xbde56fffffda9fffffef9ff578c50bc78cb3117c79e679efffffffffffff92ab5d4751fffffffffffffe4aad751d476a9a9000003ff0000054601c0000000000001b5528ae2b800000000003ed0000000001faafa5d57f0fffa3f81f9fe7
  | 4, 15 => 0x5f39e3fdfbadc7dfdf7bdffbffff5ffffcfffffff9fffff95656fffffc00d7fbfa99f61feefc7b76e6edf7f7dffefdeabe9545dc1bbe8fe07e7b97fffff7bf7f6ee4aad751c45bdcbb7ffba9bbffddb6ffff7eefed7377a6eff3fe5fdef5
  | 5, 0 => 0xfff9c7ffeb3fdfff5e7fdfffff6edffeeaffe4a24551d47fff9c7ffeb3fd92a1454551feefedf77faffff3fe5fdff7fffdefffffffdfffffffdffffaff5fd7fcfffa3fd1f9fe7fffffffffffffffffffffffffffffffffffff5fefff7fdf
  | 5, 1 => 0xffffffffffffffffffffffff7df7bfffffb735feffe77de942547f5ff000edffe2b9fe3fffffffffffff4bed7f1fc7a1c63c0a14c02ba0e1862083fffffbefdfb7b5fefff7f9ec6744e32656448222490040beafe5f57f8fffb3fe1fdff7
  | 5, 2 => 0xfebfd7f5ff3ffedffe7ffffe55049ffeea003ff76cae7f8fffffefbf7edeffffffffef918c108c18491104c186218adf79c7ffeb2dcfff5e7bdffbfffffffffffffffffffffff954007fea800092000001503fffffffffffffffffffffff
  | 5, 3 => 0xbdefffffffdbb92ab5c47517ffffffffffffffffffffffffffffffffffffffffffffffe0510b43873002e838608060ea90040000000e85407e0a83ffd5bfffff003ffffffe7f8fffbf7fffbbfffffdf7fffff7df7bfffffb724aad741546
  | 5, 4 => 0xffffffffffdbbffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffeffdff7feffff7ffdffffffff887ffe83fdfff4a7fdfff7df7bfffffb73fffffef7fe7fbbf3fdfbbff3cedd777ddfffffffffffffffbff7fdff7
  | 5, 5 => 0xffdbb5ef9a9bbffddb7ffbf7fffffffffffffffffffffffa8ae9755fc1bbe8fe06e7f97ff401ffaa0fb75d429f67dfffd987ffaa3fdffd5a7fdfffffffffffffb7bfffffffffefebfd6f1f72deedffe7ffefbfffff7bf7f6effffffffefd
  | 5, 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8718f4387348e4828610841df756fffffeccffffffb9ffbfffffffffffff5fefff7fdffffffdefdfdbbffffffffbf778f71fd7fcb73b7ff9ef7fe
  | 5, 7 => 0xfff9c7ffeb3fdfff5e7fdfffeefedf77faffff3fe5fdff7df7decab57c10ffffffbcae3fffff3af5f26bfffffffebcffffffffffffffffffffffffffe712ad0c043ffd79ff2b8912527ddfe800fcff92b1fc200001d52a0003a1500a87e0
  | 5, 8 => 0xc650063220244c310218862bffe71fffacff75fc79f77dfdf7defffffedcffffffbdff88608c4306248ce030418861956407fffc000fffea2b9fe3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 9 => 0xffffffffffffffffffffffffffc51fffacfb7ffd79fe7fffffe97fffc3ff92aa054751fff6edffeeafffff76dffffffebfd7f5ff3ffc5fbe7dff7ef7bfffffff6effffffbfffdffd006faa02ccff54a7f9efbfffffffffffffffffffffff
  | 5, 10 => 0x7fbbf2f9f3ade7dfdf7ffefa821854107048ea038018861fffe97fffc3fffafe07e7f9fffffffffffffefbbf7ddf779d6defffffc98fffffebdff3ffffffffffffe5baf7d5f57df7defffffc10ffffffbdfe3ffffffffffffefbbf7ddf77
  | 5, 11 => 0xfff56cab57c00fffffff8ae3fffffffffffffffffffffffffffffffffffffffffffffffeefedf77fafffe3fc5f9fe7ffffffffffffffffffffffff19d13089150030cc9a6208895656fffffc00beefda31dc2119138c9950030cc9a22188
  | 5, 12 => 0xffd127ffbabedffddb7f9fffffffffffffffffffffffffffebfd7f5ff3ff80ab454751ffaff5fd7fcfffb7ff9fffffffdbb7ffbabffbecd9777ddfeefa5f77f0ffff3fa1fdff7fffffdefdfdbbbeefdf779d7fffffffffffffffffffffff
  | 5, 13 => 0xfffffefbf7edeffffffffefbffd01ffff0fb7fffa9fe7ff956147ffeb000fff5e2b9fe3fffedffffaffffffedffffffffffefbf7ede92ab5d4741bff401ffaa0003fd529fe7f8ffd004aa0000092000540003ffe71bef8cb73ffd79ff7be
  | 5, 14 => 0xbdefffffffdbbbeefde77dd7fffffffffffffffffffffffdf5007fea82ccff54a7b9ffbffffffffffffefbbf7ddf77fffffffffffffffffffffffffffffffffffffffffffffffb9afb7ddfe9bbfcff96f7fd600901d57f000202a8000540
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 94 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 94 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 760 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 760 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 760 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 760 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 2
  | 6 => 28
  | 7 => 304
  | 8 => 173
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbab13b15aefb1443
  | 6, 0 => 0xf9e98319eec719adeb5ac058e2777453e207c163dd452f46dc64b0e3c07f2869bf4570e1ba2e457daf51dac3ae781eaba070cfb19d7fd5c39a60d8948b1a039c7ab8b40a799ea4ed6abbddfc676af8875c6255f94461082e37e19f112cb5baab1ec117201c2d7f66059fa9eb00361518
  | 7, 0 => 0x2ba14e5f2b4011342b072acb29d8b8d128dfbbe027b71d74278a8ea827658a0527531fb926cf67d326256a522616ccf425302d0b24f07c4d24d2d63e249f76b323d66c0123a126b023981680237cdf75228d49a2221090222170420620e552501f370ef21c9b82401c70dd7c1baa89ce1acd78dd17d2649717c643f816d9da4616a045db1677a17613f7d32513a9910b1320f996130cb9c812344f2211ed677b1137c776101383e80f3ad1d20f352e630c7697f70ac65b25098bc15f097076e2091783d607c4f17b079798d6074f5184060a6a3f05adbcb6051cb4530508f76c04bc78390469870f039d8bc802cd2a110285c8da014f167100b040de009cca1d
  | 7, 1 => 0x5f0aed525ec6fa7f5e542e935d2738d75d2251fb5b2b97465aa9b19959b50b9859775ad4592b844c58ff5b215756bf3654f0ea9853877f1851b27c0b508cb8125020cc434f794c924e9035b54d51dbb64cd704a94be2eb4c4a1cc89e49632c6446f7d7e6466e5e9843c02be1422c28b8421dfd1941c9edef3fa462ac3f30f0a73e2400eb3d459d153c7aba583c5a87423b7ba0d23ac8ab9f3a6460413a13611739b588833976f41c3757743e36fff84636e9b4de36492f2e341521d832f7a62632607e9c3206d5b731e42914313a5c5430fdb59830cc821c30a6a31f30166e862eecde952e51cea52dc2dfc42dc2b55f2db8c1c32d3c4e342d0125432bb7946e
  | 7, 2 => 0x9bd73eb197acbdb197033c9d95100f30950e478c9066cae38f9cdb348f81c05e8eac1c1c8e9fe9448e26ef948dc0fb368d6196138c5bedf68befe1b18ad60a1f8a6c67b389a815928955c3758945739187df43fd846045eb84288f378422344c83b5fb24829bc4ac8146080f8114bdd58031dae5800163fe7f16c98d7f0181c57ddf8e827d6d98b07b6057077b2df68d7a7d51517a4dbe1a7a38b05679f6d08479d4591d78273e6277951792758fe13d7570c6d2744b2fc673da92ed722f1a6071b9222870c409cc7050e3036dd75a706cd6c8606889e07367cc19c66770f19464b2fce3640b0b2163e67dd563e0daa363a8c23d62ccf2c460fd27c85fc44400
  | 7, 3 => 0xd70629ebd66adc9dd5f04245d4f9c91cd3e96be5d258d557d2239776d1f036bacfd87c68ceb9b6ddcdb5eb8acd6bcaf0ccf611f9ca0578e5c9f06b21c8b49109c62dc337c11c134cc03691f8bffc32d1bf9f569dbec27b49bea24833be31eb63bdde9a4abd0f724abaa2c51eba1b9cc9b7599c14b73af671b5c738d6b5c72fceb3e0c6e7b398956eb2ab3aa7b28eac9cb1e2c690b1bad7c1b01f7f16afeeef04af18598aae42d19aac013418abd70eb2a8ed981ba890d603a84c7657a78d6583a7732e94a750c4cfa4c3c76aa49e2640a46037bda11d15f3a11191f4a0d8e4b19fedda199f9ed0dc9ee8402f9e2165459d693aad9d2c109c9d09b6859cfce02b
  | 7, 4 => 0xffa51c9eff1faa50fe3a0db3fe2600bafdb3b671fd5d2f32fcef2995fb762a92fb48ea22f9ac929ff9668d81f72cb833f5aa601df494334ef477ebd1f2eaf353f29d48ebf0efa983ee232b98ec3446d8eb693e5beb5b6847eab87239ea27aeb4e772088ce6750898e5fdd998e453c108e3d1af63e2989782e270f368e1f47ebbe11b01c6df9f142bdf752a01debad3e1de4dcd44dc48edbadc3ecb7bdc2f9540dc1e7956db640746db126aabdaeafa2fdac79d07d7eff94dd7c9d0fdd7b78622
  | 8, 0 => 0x64fe0ced62c0d36d61ea5a3f610435b360e283725d931383586cdc5d57071c3855eec6f455ca6f1f53064a7250a5f51e4b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c4127055141063c8740c7e7073f2081f13ef803273d4653de3cecc752378e462f375cae673674907335758c3a353ad8eb343d60ba31cd2cc22dbc729b29d9da5e298a64c928775138281f543524ebbc022337f35b1aea0a4d1a017ca41795e897166637bb15d5932113753dcd11f56dd8113370610fccaf800f3fa5900ebc67fb0e0eabe20dd52f760c0d30c809cffd82089092cb0833f081074f616d053879fc04d9263802aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0xbf932072bf203be4beaa9bedbb57e24fb8d96746b8c5c946b87c35b6b2f317fab29d1a79b1c03c6db074c118aec60e88ad5b52d7ad2b887faa179779a445f1fca390573ea31aba40a2801d8d9ea809f79d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8e6174548dbb17a38d4cfa1f8cbc55858c564a1f8a5c0031878bfb7786ca8c498584a56f8552cf17847d64f584515c6283f51b8581c436db7df89e587d7af2fe7b9511f577e7dc9d77cb5356769239d8767fbeac762e800a7583527674b531aa748f851c73f5bfea73ce2ab66ffad12e6fdeeb236fc605806be756ea69dfb634687be4eb6673a3f3
  | 8, 2 => 0xff4ee851fbb07c3ffad91c3efa8ae9a3f9cf5244f98822def60d202bf4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf08bbb4af023cf4bee7ae469ed407379eb937f53ea6b2033ea52f08fe6c5ad87e682d354e04b7191def13f23dd4e61d9dbe4cf51d9ce1a0cd8a178c2d85ec19bd3803890d305d437d2cc32a8d12c9509cf539ec1cd087d4bcbf8a2e1cad798a1c8200e9bc7b2b977c6961c3bc28895cfc2838668c23db30dc0847af0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x218401002010c200
  | 6, 0 => 0x100200004304000086080000801000010020000100404008608000080100001002000043040000400800010c1000010020000200400004008000040101000802020010040400200808004010140218400001004040020080800401010008020200200400004008000040101
  | 7, 0 => 0x2000000000000000800000010000000000000000000000000000001001002000020040000000000000000000000002000000040000000800000000000000000000000000000080000000000000000000000400000000000000100000000000000000000000800000010000000200100404000000080000001
  | 7, 1 => 0x2004304000000000000000010021820000000004000000000000000000000000000000000000000000000100000002004304000000000800000000000000200000004000000000000001000000000010040400000008000000000000000000000040000000000000000000000200430400000000080000001
  | 7, 2 => 0x2000000040000000000000000000000000000004008608000000000000000000000000000000000000000000000000000000000000000800000000000000200200400000000000000001000000020000000400860800000000100000000000000000000000800000000000000000000004000000080000000
  | 7, 3 => 0x40000000000000000000000200000000000000080000000000000020020040000000000000000100000002000000040000000800000010000000200000004002008080000000000000000000000400000000000000000100200001004040000000800000010000000000000000000000080080100
  | 7, 4 => 0x80000000000000020000000400200808000000100000000000000040086080000000000008020200000004000000000000000000000020000000000000000010c100000000000000000000000008000000100000000000000040000000800000000000000200000000000000000000000
  | 7, 5 => 0x218200000000000000000000000010000000200000004000000080040101000000000000000000000008000000100000000000000040000000800000010000000000000000000000000040101000000020000000000400800000000000000002000000040000000000000000000000200000000000000080000001
  | 7, 6 => 0x20000000400000008000000100000002000000000000000800000010000000000000004000000080000001001002000000000000000008010c1000000000000200400000000000000001000000020020040000000000000000100000000000000040000000000000000000000000000004000000080000000
  | 7, 7 => 0x40000000000000000000000200100404000000080000001000000020000000000000008000000100000000000000040020080800000010000000000000004000000000000000000000000000000000000000000000000100200000000000000000800000010000000000000000000000080000001
  | 7, 8 => 0x2000000000000000800000000000000200000000000000080000000000000020010040400000008000000100000000000000000000000000000000000000200000000000000000000000001002000000000400000000000000100000000000000000000000000000000000000000000004000000000000001
  | 7, 9 => 0x100404008608000000001000000020000000400000000000000000000000004304000000000000000010000000200000000000000000000000
  | 8, 0 => 0x200000000000000000000001000000000000000000000008000000000000000000000000000000800000010000000200000004000000080000000000000000000000400000000000000100000002000000040000000000000010000000200000004000000000000000
  | 8, 1 => 0x800000010000000000000000000000000000001000000000000000400000000000000000000002000000000000000800000010000000200000000000000000000001000000000000000000000008000000000000002000000040000000800000000000000000000000000000000000001
  | 8, 2 => 0x200000000000000000000000000000000000000000000008000000100000000000000040000000000000010000000000000004000000080000000000000000000000400000000000000100000000000000000000000000000010000000200000004000000000000000
  | 8, 3 => 0x2000000000000000000000010000000200000000000000080000000000000020000000000000008000000000000000000000000000000800000010000000200000000000000080000001000000020000000400000000000000000000000000000040000000800000000000000000000004000000000000001
  | 8, 4 => 0x10000000200000004000000000000000000000000000000400000000000000000000002000000000000000000000000000000200000004000000000000001000000020000000000000008000000100000000000000040000000800000000000000200000000000000080000001
  | 8, 5 => 0x1000000020000000400000008000000100000002000000040000000000000000000000000000004000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 283 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 283 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1686 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1680 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1686 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)))))) (range_split (range_split (range_split (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 (range_split z7_1072 z7_1088)) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 (range_split z7_1168 z7_1184)) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248))))) (range_split (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)))) (range_split (range_split (range_split z7_1472 (range_split z7_1488 z7_1504)) (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568))) (range_split (range_split z7_1584 (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1154 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 1152 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1154 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560)))))) (range_split (range_split (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704)))) (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 (range_split z8_832 z8_848))))) (range_split (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 (range_split z8_976 z8_992)))) (range_split (range_split (range_split z8_1008 z8_1024) (range_split z8_1040 (range_split z8_1056 z8_1072))) (range_split (range_split z8_1088 z8_1104) (range_split z8_1120 (range_split z8_1136 z8_1152)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 60 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281730629662848919294106474588930048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110814__k11_aux

theorem PEqualNP.Outside.V_meta_110814__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730629662848919294106474588930048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281730629662848919294106474588930048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110814__k11_aux.upper, PEqualNP.Outside.V_meta_110814__k11_aux.lower⟩
