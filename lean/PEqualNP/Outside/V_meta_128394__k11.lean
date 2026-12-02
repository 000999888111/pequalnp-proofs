import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128394__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x5454f0f05454f0f05454f0f05454f0f05454f0f05454f0f05454f0f05454f0f0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x50a0f00050a0f00050a0f00050a0f00050a0f00050a0f00050a0f00050a0f0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00cfcc0f00cfcc0f00cfcc0f00cfcc0f0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x5555ffff444400005555ffff444400005555ffff444400005555ffff44440000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55aaff000000000055aaff000000000055aaff000000000055aaff00000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffccffcccc000000ffccffcccc000000ffccffcccc000000ffccffcccc0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x454e0f00454e0f00454e0f00454e0f00454e0f00454e0f00454e0f00454e0f0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5555ffff5454f0f05555ffff5454f0f05555ffff5454f0f05555ffff5454f0f0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55aaff0050a0f00055aaff0050a0f00055aaff0050a0f00055aaff0050a0f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffccff0cfcc0f000ffccff0cfcc0f000ffccff0cfcc0f000ffccff0cfcc0f0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x55eeff444400000055eeff444400000055eeff444400000055eeff44440000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x55eeff0454e0f00055eeff0454e0f00055eeff0454e0f00055eeff0454e0f0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (2, 18), (3, 7), (21, 5), (23, 7), (16, 18), (16, 20), (19, 18), (21, 20), (23, 22)]
def r1sG : List Nat := [0, 1, 2, 2, 3, 21, 23, 16, 16, 19, 21, 23]
def r2sG : List Nat := [4, 5, 6, 18, 7, 5, 7, 18, 20, 18, 20, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937825796]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0c60a5ce72
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf88d77adc072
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (12, 4), (21, 5), (9, 13), (12, 13), (29, 13), (16, 20), (21, 20), (28, 20)]
def r1sG : List Nat := [0, 1, 12, 21, 9, 12, 29, 16, 21, 28]
def r2sG : List Nat := [4, 5, 4, 5, 13, 13, 13, 20, 20, 20]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe14b216bdc9a0b92d7564fbbd1c462c8865805667e9bef7057a08a914ea4f45b3695999311a1f25e
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc3030303cc00cc030300000cccc00030303030c000c0022222222
  | 0, 1 => 0x2020202000cc00cd1111111888800033223322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x352c4320b4352a452094352043820452074350645240432104
  | 5, 0, 0 => 0x35204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdc939d348f236c9915a
  | 0, 1 => 0x14862ea55237e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc001c380e03ff1c07a
  | 0, 1 => 0x7ae3f850007a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 4), (2, 6), (2, 18), (12, 4), (10, 14), (10, 26), (12, 14), (30, 14), (16, 18), (16, 20), (28, 20), (30, 22), (24, 26), (30, 26)]
def r1sG : List Nat := [0, 2, 2, 12, 10, 10, 12, 30, 16, 16, 28, 30, 24, 30]
def r2sG : List Nat := [4, 6, 18, 4, 14, 26, 14, 14, 18, 20, 20, 22, 26, 26]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [33114701431812]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 43
  | 5 => 23
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecbe9476e9564709e17a4c91df3ed1fadef16efbde11ff24dd7fd24dd3935756c84f0f71c4e6c204bd212104b8ae3f5eb64f4bfdad69f779aa01aa0c943eba597c8566f263a7ba1b61c2f0b0601c866258637236487511da3f6626583f3835163d4dffb63bfdd8eb3bc70fa5389e7edf36ae4fe33481e315329236f6322ed3842d73ec1c263ae93824531d1e1cd96c1919065d3c19039664137343070e6e7dd00b55d1400ae0a10a03f3aa1e
  | 5, 0 => 0xecbe9476e7827bf7e374b20ee17a4c91de11ff24c9b6fb73c84f0f71bc639874aeb30c78ad69f779a757d74d8f1068278908f2205afd4e8e58637236571d9d084f93a7ba4f6588613f6626583c68d64536e74ff5360efcfa268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00014141416aa2000044444444aaaa888954015402828282844440000
  | 0, 1 => 0xaaab51500002aa82aa8555511112222222301010100028002855550000
  | 0, 2 => 0x8888808155555402a800000545444442222aaab10011002a002a0055005000
  | 0, 3 => 0xaaaaa0a14140000222222005454545400aa00ab55115510000222255055505
  | 0, 4 => 0x5550555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2025014081113408101242110444302044421004442011cb408418f408e044420d1c4430204b408100a42011094207106414204440c20404
  | 4, 0, 1 => 0x20419b404710f4202106408400642022c6421804440446cf421a0524081119408110f421810642011c440812cf4202057404710045950444
  | 4, 0, 2 => 0x20111b404401b4202044420112047c27844081100420205d42012db420204b408100b420270a4
  | 5, 0, 0 => 0x20d0811148081106500808419080950445202047114809c044521a081114008110f42020444948081784520204401402011c442020446d56202044520204429432020445
  | 5, 0, 1 => 0x20111b42020442d5f2020445008081110008110042020443d4020204b4
  | 6, 0, 0 => 0x2020444
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb321337f2028b6fedbcf8b322880
  | 0, 1 => 0x1fec80f3e3fc95d268800003f80
  | 0, 2 => 0xa203ff8f202cb65dfe8b0b3e3cc8
  | 0, 3 => 0xff22c80a2c2cfe0c1fcfe00dbfff
  | 0, 4 => 0x1337
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x343124e4939f6ffdb0f03b6f924
  | 0, 1 => 0x36ff24fbeff2d18248d2382ff24
  | 0, 2 => 0xe7dbff4c083ff61b6f0f0c3c30f0
  | 0, 3 => 0xfffce00e7d3fff3c3f9f6034b1f4
  | 0, 4 => 0x3f2f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_57 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (2, 6), (2, 18), (3, 7), (12, 4), (21, 5), (23, 7), (9, 13), (10, 14), (10, 26), (11, 15), (12, 13), (12, 14), (29, 13), (30, 14), (31, 15), (16, 18), (16, 20), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (24, 26), (27, 26), (30, 26)]
def r1sG : List Nat := [0, 1, 2, 2, 3, 12, 21, 23, 9, 10, 10, 11, 12, 12, 29, 30, 31, 16, 16, 19, 21, 28, 23, 30, 24, 27, 30]
def r2sG : List Nat := [4, 5, 6, 18, 7, 4, 5, 7, 13, 14, 26, 15, 13, 14, 13, 14, 15, 18, 20, 18, 20, 20, 22, 22, 26, 26, 26]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [34218524804100]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 4
  | 5 => 94
  | 6 => 128
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901e4251aca9507132565c6e9d2
  | 5, 0 => 0xab74c89aa7ae2369a6f4c566a646d9089d6c431498b3bfd595b6fd7c92d31be08b36f51b8acfdfff842e50c982a52fae8070fc6a7e3570eb7de578b17cd6ad037b7de2717ae11e40797721737368a1d67328194e6a2972986a0382f4623f71865b8df9dd58f770b156b0eb00550d7fce51e7c3864c72cea84c06f15e49a89f2448c1ab4047edd57645fb256443f55cf9435fc70c42ec4d2341f0a53841c8efa73fbdc28e3cb3caff38474d12378c1b0b32f3ca58302ceae62fe385f42fd44b0c2fadeba623c7602020d08b5f2061284f1fb5ca211f578faf1b33337817371abf12eb2047127d48790fa97ca70caec5ce0b99f6f508d8769f025dc5c70174bb57
  | 5, 1 => 0xfaf7c734fad581c8f6f65b19f55dd44ff489cb05f333b5c6f18358eff022270de556e9ace233d50ee0e55597e00cf3ffdeae46bad8656ea2d554551bd405d5a4d3e09163d32203adcfbd835ccc1e6727c48378e5c36bcc95bd467f62ba1b872db7a3286bb6fda74ab5c95c32b59c7568b2780afdacc34811
  | 6, 0 => 0x7a96225578b3a66d78a547bc776eabe0764585d5736c0bfb7308fdf9712a8d656f28fa686e312aad6c6f13c16be43cfb6b17bd386b00efa66add4a6463f4caac62c36fa262446dd561b03f6d6011f9b35f84236f5e2e0e305c34cd135aa3dacd584d6a3b5606e488556b85ef5171b7b949a89f2449a52f424975830c43932059435fc70c428d03543fd137863f4a3df73f1826db3c94afaa36c6fe85359062a930b117c62e71161b2e0794482c4f215329bbdef927bebc3027b9bfe125bdec562515df9721c6893b1fe940211e69702e1e2ba0b81e2551cb1ceeb5ef1b2ce852151f25271301e526105d54730974d4bb07433e020728aace00dfd255001d64ce
  | 6, 1 => 0xffbd0d8efe96cb13fdf2ee4ffd9f3052fab66673f9818a2df7eebdabf4e7e3c8f1063df3ef362d54eea19148ee9983a6ec16e3e1eba23326eb523aecea70d81ce67ee6c5e5db76aae5514195e214b9b9e20eb7c4de666465d6950074d523cb02d4876499d36f260fd1cf2b62d080abebce52c4facd39c9f0caea9644ca3a6bcec9ea7394c5375be9bf55ea1abc0693beba91efa4b7f6a156b61e7e95b331484eb066581eaf19960bade2fa2fadcb392cacc34811a99b710ca973f1b5a892e44ea7ae2369a0d53b089e13164a9d7cd1db9d4bf3ff9acea37699c05aac94580ad7941bf36191223d358bf7695e839f2b3c7f95d5887de578b17d2e058d7cab4ef2
  | 7, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316b41bdfa3aacb8ff0a78f0814974979bd92b4184b723d966c62f72036599be9b2569c8b90564c9356258c480e090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000f00ff00fff00ff00f0f00f0fff0000fff0f0f0f0ccccccccaaaaaaaa
  | 0, 1 => 0xffffff00ff0000000f0f0f0ff0f0ffff0000f0f0ff00f0000000ffff0f0ff0f0
  | 0, 2 => 0xaaaaafafababababff0fff0ff000f0000fff0ffffffff0f0f0f00000cc0ccc0c
  | 0, 3 => 0xfcfcfcfcf0f0c0c0fcfc000000ff00ff3333303033333333ccccccff0000fcfc
  | 0, 4 => 0xccccc0c0cccccc0000fc00fcfcfcccccff03ff03cccccfcfffffccccfc00fc00
  | 0, 5 => 0xccfcccfc000f000f00ff00f033333300ffff0f0f0f0f000000f000f003033333
  | 0, 6 => 0xf000ff00aaaaaaffff00ffff0000ff00ccccc00000000f0ffffc00000f000f00
  | 0, 7 => 0xccccffff000000ff0303fffffff0fff0ff00ff0f0f0fffffff0fff00ffff0303
  | 0, 8 => 0xfff00000ffccccccffffffcccfcfcfcffffffff00303030300ff000000330033
  | 0, 9 => 0xf0c0f0c0fffffcfcf0f0f000fff0f0f0fffcfffcffccffccfcccfcccfffff000
  | 0, 10 => 0x3333fff0ff00ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa0400840e1808040a10080406080804
  | 5, 0, 0 => 0xe14f9e00a74101007143850400da872800d0d50e1411900a14101006143850404ba870a0809652a0400d12a4889402014381004c6a92144408050e148001aa3c7010035428c02005a8a04040095
  | 5, 0, 1 => 0xe0801a26a482a42201438504014285044538050e5410100a1c2a60035478e0400d294020068950e080804aa15202002543a3040402870a091005241488034a8429d0401439520006aa004040095
  | 5, 0, 2 => 0xe08a3300a08a0034254291020192b10a0808050e9010038a08080262543854e006a85006868950e08a2600a1ca8100c143825e00e287280402e50e080805aa1c28200b155850201528704040295
  | 5, 0, 3 => 0x3a08a0100a1c2a40401438a02006a826e0400950a0930012a1c01a1a7143850405b2853a0400d50e1412f00a488810071438100354a87045138056a0808068a1ca940201439502006a8714093805
  | 5, 0, 4 => 0xe800801aa75002020143824c00e287785001a524148a700a1dd82020142824e004a920a0403a50e0801a52a0400d3825478e049802872a0801a50e0978052a1dc8202015c0504040287280400d5
  | 5, 0, 5 => 0x3824e00e2874808a0051c080807ca1ca8220015e1402004a820068e0950e5401a1aa1dc81003542820201ea870a9000d50a90e8200a1c5020069410100a44a9504040095
  | 6, 0, 0 => 0x1c0801a714382020069c60e14101010987870a0801a60ed4282020190870a0400d60e14881003589070a0801a60e080803905839f400808060e1470100358385020069c60008a01002543853a0808060e14101010182827e040096
  | 6, 0, 1 => 0x1ca82020143850400d1c61e14101002583c70a0808060f182820201890504040096421c11402018382225008068a1c282020183820200e0960e1410100a5829f040400960e16201003583950a0808060014100342561870a080806
  | 6, 0, 2 => 0xe7c101007183950a0400d60e1410100c983ca0a0400d6001de14020140070400d1c50ef011402018385920808060014e8202014385044401a6901c282020195870a080806001c10100a54385040404160e14702006983bc0a0400d6
  | 6, 0, 3 => 0xe54101003583ca04500806421410100258282220400961e1c10100718282020048b6241c101007183cb0a080806421c29f040189070a440806001c5020201438502006b060e1413f02018385480888060a38101002582820200e096
  | 6, 0, 4 => 0x1c2a40401438504780806781410100258385020068960e1414d02018007400808050f3028202018385480808061e1c2824c018385280400d6561c2810035828c040400960008080382540072a0400d51e1c702020183bc0a0801a6
  | 6, 0, 5 => 0xe1410034358385040402a6004829102014905044408069414101002589070a0938060e08a0100259a85040400969c1c28202019087040401c60e08881007183c904500806001ca010035428202004b460e08a010035a40704500806
  | 6, 0, 6 => 0xe1410100e98007045001a51e1c281003589070a0400d60f4028202018385040400b60e1410034258007040401350ef010100718385040403e60e14f810035829f3a080806003c702020140070a00d0d50e1414f02018385045001a6
  | 6, 0, 7 => 0xe140801aa98385040402e61e1c1140201838504040526241c114020183820200e2960f2870202018907140808060f28101007183850510080600140801a254385180808060f4428202018282280400960a080801a25839f04500806
  | 7, 0, 0 => 0x421c28202018385044408060e1470202018385040401c60014101002547870a080806241c282020183853e080806001c28200694007045008050e14101002580070a0400d50e1411402018385040400d60f28282020183bc0a080806
  | 7, 0, 1 => 0x7040401c5
  | 8, 0, 0 => 0x70a080805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff81812bfc0ffd0ff904f1cfdff43803f3c7c38364c74e25949d2
  | 0, 1 => 0xfffffc1e87000187078fcf1ffff0006041e87c080001f9fb0e3020
  | 0, 2 => 0x4b29fbed7d274fd7ff9fca1f0206bc1fbffffc38278e0606898e1c
  | 0, 3 => 0xdf3fdf93c703037ce06005e00df26ce0c04d9c58f64c74f8003e3c
  | 0, 4 => 0xd930101b263a002c006e6f9cedcf4ffe47b263e7fffe76e6a1fe20
  | 0, 5 => 0xdb31db8038007c2f00601367160fff9fbec3800002800601063123
  | 0, 6 => 0x943fe40965277fd0ff9f8003f20d9301000003c7ffce0603000f00
  | 0, 7 => 0xd937f7e000007c831f9fff1ffe0f43fe7ec38fcffd7ff907ffc1c3
  | 0, 8 => 0xfe38181fa73a73fffffe7cf8f9ffffffc0418040c2f00600160043
  | 0, 9 => 0x9c3e141ffffbf278f8707f1f0e0ff3fff9fa7fef374ff5e7fff0e0
  | 0, 10 => 0xc48ff8fff07e9c080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc081002fec2380ff800f40000e0009ee3d7efdfe5d74e00159d2
  | 0, 1 => 0xffffe11c0010038502040f5fbf7003f7efc07fc0000fdfbf0bffff
  | 0, 2 => 0x2b3a4005674b85ff84001fb00ffc09ffffffffc7a000070bae08
  | 0, 3 => 0xffffffe3d6aa53ff02040fe00ff068a2c60d1458fe5d77f801fbf7
  | 0, 4 => 0xf975d39f2eb8207f007ffffae9ce03fe01f2eba73ffd74e701ff00
  | 0, 5 => 0xfff5dfe02800207f007f8345100ffc0811c2810207a007b8005163
  | 0, 6 => 0x3f60000567df80fffb801fb00f975c100000003ff02047000400
  | 0, 7 => 0xf97fffe00003dc00fdfbff5fff7e03fe01c2fffff85ff847fe0408
  | 0, 8 => 0xfe80801f2eba73ffffce7cbae9cffffffe00000007f00040340063
  | 0, 9 => 0x183f729ffffffc7afd807f5fff7ffffffff2ffe73e5ffce7ffff08
  | 0, 10 => 0x1458ffaff807ca0408
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 83 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 83 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 83 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 83 then wireAt i else 0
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
  | 5 => 136
  | 6 => 211
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7c90e31b7c052b8d78f2baf975611ce673b0c00f7255ed0b723d966c7225db9b719a64316e08f0506caeede76c6f13c1684073cb623a5b1f612db623611dfffe5ebaf8c75d14779d59e746ca599be9b2584d6a3b57eef644554f6acd53f9558e53741e8350329cd950229e764f8e5b594e18b1994b427bb344f9a39b3f73e6823bacb0453ad271c93983f252392b0e6a3756f54336872eec3598f60b2fbc1afa2e274e6d29ed984f2856841226afbc261f2e8eac1f16380d1e33f1491d85073f1ae126f5171a6e401610ad0d15ef2deb12a81bdc11413172106e95860ef46d2c0e6c83b40dc07dda0d85275b08dd1a910871e9ba08525ef40463c0d9029481ac
  | 5, 1 => 0xea5ae386e7bfa2fae7647d99e46cd8a6dcd6ff52dba6be08db59c1c8d9652b0ad957d702d710d90cd6bda791d523cb02d4268c8ad3a7587cd1144550cfeca189ce7266cdcd411603cbeb4a79cbc6b609caef1260c5c378a6c455e448c41e0c58c305114ec26a5805c1e36d3bc0efc6a9bc790777b5ce7a3fb5213178b41bdfa3ae8e567cae5d24a0ae1bb1f5ac39b21fa80eb280a7680dc9a63a8704a5e159c3a57d1fdca28e8f6f9f0b54b59ed2255d9d796ac79c6880059acea3769a55845695debbc4955267ba95328fd59518b87d92b4184b9099ead48e6344938e2de1c28e2966bd8bf12d9288c0f0ca847e490381b3d79c812fb2177f7f55407cd46ea8
  | 5, 2 => 0xfd6f0053fd0e8560f7e690a8f50f1fd4f03b6dd7f0370f67ecfc55ddea902df2
  | 6, 0 => 0x573d8064564c935655e50f0853b9c92352b9fb64522a38b650ce08e54f6aa5084f6731104e9ea6914e94281c4c6898454c67d2ee4c17dab44ad7f59e47dfadaf47bdfd5c472e25f746261df445eb01f844686d6243e31893420b31764188c1e53f63e2d23623390134868e8733d80d6532d3405c32a17189315e8b562fe39c9c2f7dd14f2d2c60c42cde55712bf9d69a2b00d0ed2956f30828ff012d2726249d24daf21d221681751f16380d1e50a10f1e3bac671c27b8bd1b578f6c1708a9251495c9761463a74f129dfe450f7afd400cb5dee50caa1e850ae759fb0aa74b430a8a4f0e0a03e2b508669b7e042f0bce03732ac5019d2ee6004cc024002ac174
  | 6, 1 => 0x9f5f58909ee863539eb86ca49db708499d5a4f72992ad461992a284c9921a6d798e3564c97d8addb954642498f5b40ab8d14c11b8ce78f53894af979887f5fa987d829ee87adece686b042d18508766b840e858a82dce69480abcf997f5dffb97f5cbff07f2d989a7f162ddf7d809bfb788001d4770f4e3f74cfc06a73d772fb73571db57151443e6f92c96d6f89a1c16f367d346ad94e756964aec269478eab6808ddca66bb133665d90366656abff2650d8ca26490fcc56432baff62f7203660815a696029e0ea6009783e5d0a1a1c5cba21e25c2e13b05b4f406c5b35c6415ab570fb58e6f25c58c2679458af97845836681f57f58c9057e66fe557647bd9
  | 6, 2 => 0xea0d2eb2e9a3dbc4e8d692d6e5c07ab4e5397cb5e402e0d9e2fca8e6e0ea08dee05b7550de17f42adc94bc9bdc45315ad96ae784d8d3f1efd8534a6bd8344ba8d7717f5dd55cb1a2d33acc35d2855e18d088ffa5ceef2316ce060c30cba2ea2ccb3a316aca5afc2cc9b67325c80ed007c4ba6a74c2e94eaec13b0927bfe4b3a3beb7bba7bce62531baa62ab4ba896e2fb9e3b15eb982c026b7fd87f4b799c159b6ae09a1b5b5bc32b58372c9b53566ecb32f8d75b2b1ba1eb1ed5575b1391e7cadfc96a0ac6dc52bac656c7fab95585aa9e72701a928e4a3a84eabcda2ce3168a25fa3a0a252f922a2514dada15198b3a096d74e9ff48b659fd341cf9f9ebb49
  | 6, 3 => 0xff95238afed8b612fe66fc6bfb6ff64ff93d6d4cf7af5776f609668af51082ecf414f67ff414322bf2c3a399f1e8a254f16c2f4cf0f4f725ed2257f0ecfb3426ec5232c0ec2a0a81eba9b53b
  | 7, 0 => 0xc3e14ac6b98e8086b762f0af9dcd98c68fd54a877f5dffb934b0cb8f2c3561912583c69921a8620b20b0149c202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x68908400c93208018a071000180e2006481c4008521080082421003140220028014400840088008203100340412004880c4000a0388019201100314842008418a4000000000400000000080e20003014400c501880192421000000a101000000040001840404051002100e2000001c202002104040062080a1006200
  | 1 => 0xc410000190200001044000062880000c11000000c20000038400004088000085100001082000032440000010800000a1006480c401003148008205100400c9200628144010131080082071000488420064814400c5310800040310024041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5955134911d030f38b34d20c2ca2452070470861440c2040
  | 5, 1 => 0x8601d24df11e74f3870cf0da50451c05b6856583cd5174d7
  | 5, 2 => 0x2009a89c73821800939a00821e55a43208ce8011c71924e2
  | 5, 3 => 0x431dc2d61874cc90736139e08706992235e8473625e6892
  | 5, 4 => 0xac405c707a92
  | 6, 0 => 0x3adcb1b4e1f1c8737238ec421c33b0bc73b0bcd3aeb4736c
  | 6, 1 => 0x3b3c743ac1ceceecb2bf3233b4ecc7cc7b7038738e0c11cd
  | 6, 2 => 0xbc2d87cc7c88bf338dd72372bcdcefcf3b33cc3c86bcecce
  | 6, 3 => 0x1f2cf6d4d3addb2b48d8e36dbc2b2c3accedbc736ddacbef
  | 6, 4 => 0x387d72187d4ecb2df20c73aed6fb8dcb5b4dcadb07b8eb4e
  | 6, 5 => 0xd08e0dd38bc7b08377d2c1b8dec382b2ce373b3cafb0dc8e
  | 6, 6 => 0x2fc06e06b0e38dcc7cc70ac0efb2c
  | 7, 0 => 0xe34d38d38d34d34d34d38d34d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 94 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 94 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 128 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_51

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_57

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 4), (0, 32), (2, 6), (2, 18), (2, 34), (12, 4), (10, 14), (10, 26), (10, 42), (12, 14), (30, 14), (16, 18), (16, 20), (16, 48), (28, 20), (30, 22), (24, 26), (30, 26), (58, 26), (40, 32), (44, 36), (40, 42), (58, 42), (44, 46), (62, 46), (56, 48), (58, 50), (60, 52), (62, 54)]
def r1sG : List Nat := [0, 0, 2, 2, 2, 12, 10, 10, 10, 12, 30, 16, 16, 16, 28, 30, 24, 30, 58, 40, 44, 40, 58, 44, 62, 56, 58, 60, 62]
def r2sG : List Nat := [4, 32, 6, 18, 34, 4, 14, 26, 42, 14, 14, 18, 20, 48, 20, 22, 26, 26, 26, 32, 36, 42, 42, 46, 46, 48, 50, 52, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [11184364454926, 26655306155026]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 18
  | 4 => 281
  | 5 => 327
  | 6 => 119
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4dafe5eee9b44fee19dc074dbc7439586226939833111026e6f2ecc60776ece5c6ec4135a4f46c141b677a9396b04d72c6961fd26451cb1253eb5db1d90bd770c63865d027f84e5
  | 4, 0 => 0x385b44a435e98936350cfcd7340e57f931bd509e319961ab2e81977d2dd8b08a2c877eb32bb9f26a2b94d4ca2af879f92a39161b2a24d94a297dac5b292da3ac291510ed2669d172260eb5e025dc585424fc5f2023f4db2423a5302422d3f52d1fd019091f92947e1df04e431dc7489c1d02a5a61b8ad7cc1a74ee9d1a02887019aef142192c25f818852085175fbde216d9edaa15ce2ee714d48b41143b6781142cd2f613c4bcef12c9810d127b8e9e12111442109a355a1066a8400ed17aec0de883bf0d9a5c860d6730820bce33950a6b394409779bb60948dd5b0837eaf5078103c0069d89b8056697ec0527ee58043a571c0154c89c009ccf140095ed35
  | 4, 1 => 0x6dd60b696d93b14b6d24c1016cc7d73c6cc5c0f86c865dce6bd6de086b7d3ee06a7aa7706a6569266a4492b968c1ad4d680b02a767fda84467709bd065a105b06546d527640257ec638f70c462ddedb261e2da9a61c59d7d5eb0aec75e8362185d9817885d30a7335c930db15bb52f665b941fff598ce5175984e02a54e9269c51d322125077d37b50655ac8504a86e14f3fc3de4ec5b4d44d2017db4c65b1e04c57f72f4c2a93234af5d0e44a0d20ad4994d99c48f455d548ad8a7447f815ae47ea97824567444d4566671043e04d834327c92942ca6454422531b941882fea40fe98b03fa60df33f549c843e6441db3d4b8ff93b74d44439fe4727390502f8
  | 4, 2 => 0xa50e30cca4ac05b5a268806fa0d78482a0065d499fcae5e09fa4ae359d7d05d89b0263209a98009f997878d39940b1db990af5cc98cd714198696c50977d652896905b43953b708294a9e161946ae626946a92c0942c53bf92aa88ef90531dfb8efac8a08ea914de8e12d56c8cf145038ca6cc138af72c398ac4a4db89dc144888dd1cc987e1fb7e8754f1a98706247e86b0ae328506026884f78b8984d8292683ac18c9825fae1e818c09c9816bb5fd8118493a7fc867027f57282d7ed654947c36f6227bd0f0847b5db2157b0c321d7921c5677886dfb5779f57d97795399574bb2797749bb6d773458c3770eb3c24704d8b65703da2767013f6996f1e8d81
  | 4, 3 => 0xec734e3dec2314b1e931544de8113289e7cd4c5ee7770468e75eda9be4b430a5e02b2d16dbef82ceda2104fbd9f53334d898454fd8830705d7a55900d4acc675d4713d06d27ec6fccf2df21aceb14f81cc50acadcc1e837fcb730ceecb49b2b7caa3dd9fca00d279c637cc52c6124ce2c49e7cbcc4707d7ec0f12877bee9ed8fbd76ecb5bcd71755bcc05bddbc054117b9f28a3db9136ec3b86a4024b7b2777bb772c6b7b68214eeb5c26340b4794710b376fe21b34ca1f0b2ab5a64b28de920b1b27b2ab10756ceb0608767b04fb97eb042cf98afd2b064ad2d9eddacbf3927ac4e03b6aba503acab915363aa6a63dba99ff4eca98c235ea8275557a6e53862
  | 4, 4 => 0xfe32684cfe145bbbfcda6da0fcc6b2bdfaff2b00fa9878fafa1d7534f8b71d6af8900673f78367d1f77aa352f59ad88cf4657297f355c948f26a93def1c9b6a8f1c24380f0d01658effa7530eea520b6ee8f3159ed75d7b3ecf3f273ecd9f8efecc5f335
  | 5, 0 => 0x2a6789062927cf3927db0917272628572687de032669d17226576788255adc7524563df822109813220d9f5f214339c42142851b202338c31fd40ed61fd019091fc57e8b1ee1078c1df04e431d61c2c01cdcf29c1bcefb5a1b50c1341a9d77781a0f227719653b0e1905bf3718e4bdb21835e12d17e87b52178846bd1705aad416e2924c15513cc8152f6ea613c2744b11fecd1d1175ed29113c6f3e1022c2150fcb7ece0f44d0540f1497990e311d910dafe22a0cbb82310c82ab260bc244f80bbf66490ba883710b74f3930932feed08a9ffa808469cb306627697045a46960417e6a7037e6fc0022c0cd3021ec10301b1090d016ffcd400bdb5b0004ab143
  | 5, 1 => 0x6010389c5fd1bb365f57a9cd5f2d63365dca35185c7cba755c18327b5bd068985b71688f580b6754573e155155eaea3d5428e49653ed498852c1c430528964bd52128bf3517d44f05170ab99514582bd51286d75509773b64eeeb3304e5b7ade4deda8d84cfad8264b791fdb4b3eb5484789a4e84739a1cc454bb9b842ca645442c9e33142c6ea7d41d521e33feed87d3f2f63613d20f1e23cbc83763bdfc0e53b2b67353a3c215e3a2f5abd3a1a3ed239af71a93950e477392cf584380d0be237888cea3774ea92372f608136152b5634f7db2734a6558234a5922a31cca9f43181cd3d316e7b20309506752fca56fc2e6c9c822c8ff2f92c61ce8f2b886efd
  | 5, 2 => 0x87bc4b5a876aa7d78669e86d865c9c9d861cffd98606193184f78b89831ab1fb829fc5f6826ddbb081e25ace81e0122a81c6cfda81695a9a8101d1ad80b55940801a738e7f9d03a67f263f577e877f167d50b5127c4ebb707b3207927afb2b407ad920107a85c1277a3b845778787952783f3188779539957755bc8576b2215a766d832b765bc87c75b7732975699f4274bb2797745954d17419f1a77310d2b9730943257229f6b771d6847d70ee27226fdf1a9f6f14c5fc6ebea85c6e926f9b6e0708206db5173f6d3499896c1f8fb06be0410f6b7d3ee069b508836926e01e690a5ef566fd52456616f5f165dff9b865a105b06426a18a6420a5396151c297
  | 5, 3 => 0xbec272d1be3a0dcfbcff5718bc2dc9f2bc0cdae9bb0ffea6b7f41b40b7e34d57b546babab3b201b7b34ca1f0b34ab150b324e73cb1fdf7b4b1456708b11fb737b042cf98afbae930af1b074fae78cc3bac3f998ea8c4f46da823f2f5a81ddcb9a8085d01a6d39ca6a6625dd1a648e7fda5d10536a48c6bd9a38e6faea3877d49a2198beea17680c8a13990b7a10c0caca0d445b4a061051a9e245ffc9e2167489c0c6c639aea06929a28fed49940b1db9889ec589799dfe3968e5c79963ca8b79574bb9d95275f7494ec9b049475c41e942c53bf916fa82190fa34119070b0a28ffd41e38d38118f8be4e67b89f79d9089f341f788ff49d6887d051d87d635b6
  | 5, 4 => 0xf8ce67cbf8bdf010f78367d1f77008d4f7226b51f622c532f487864cf36692a9f300fe13f2de7654f244e3baf17836bff07a2bc0ef35e719ef0a9841ee72c6f2ed9b18c5ed43dd36ecfbc711ecf3f273ebb9a515eb3a6b3eea549401e8fe1382e7bec0efe73f6346e5c20c22e4c41cb7e17f5a1be0579e86dfe2c99fdf38ecd9dcdc463bdc6abb92dbdbc176db598cfbdae35ed7d99d5e5cd93e6392d898454fd7338cf5d70faa1ed5c56a0bd3121fb7d2b3ad31d2b03950d274d94fd2377178d1946652ce9e5db4ce83e896ce373aefcd847382cc9ddfbccc24c4c5cb4d68b6c90f940ac46aab2ec45ce933c44fa73ec398c300c13a7683c0a7029cbf460b54
  | 5, 5 => 0xff16fbaafe27bc6efcc6b2bdfc73f3f6fa49a37cf955d759f8eb9786
  | 6, 0 => 0x8f69c98f8f4fdf338efe3bb08d99ad0a8a016f898973a603889565868782d8ed8730977f86b9d330861b12ef7f938b087e405ff47c4ebb7079c621507881bafb76a859d57310d2b9709df2ce6d738d916d34998968e55670655dc8f16304fc68606281995a55580959d742f4582b078f55ef0eb752d249214cdf4d914a5d770a4968b5bc42f2ed2f41add2ab3f087e6b39020ef938289a4e3600305b33f562682deafb6129a42bec28d6cd9d2767a2af24708675209953102078518b1f7c0f2b1f1bda961cc3027f1b56082417b655ee154376031355d8d1133c174a12aa09b810c692c60fda308c0df60a700b120399045a4696040787cf01dd3755005183e9
  | 6, 1 => 0xff16fbaafeb5ff2afe1adfc2fafa2682fa9491ecf6065acbf5d9e939f52eac9ef4d7710ff487864cf47a3a7cf34d38eeeed2f71fed559ffbeca51cf5e7eb325fe3fe4f6be36f554fe276f2b0e0d1f76bdec720cedcb00d7adaa5b390d99adcbfd6177c6fd5cacec8d23e4318c98f066ec8ce0a5cc5cda1a8c492eaf1c3c15dcbc2a3927fc0df620fbcda4e93b6ae9b28afb786ceaf9bf0daad4d0140ac1fffb2ab220387a9ad1fc7a90a14a1a5b7f3d5a5a62ac9a1bc92ada0d445b49f2d73bc9d084f769c0957f79a7f6c6e988dc7ea96e7e5529475056793787a54
  | 7, 0 => 0xfd6d7d12f438b0cee12e7098d1229a47c872f5e8a21300479e7b792b9c08994085d3f3cd8159b529616ad6cd4a8681081a3d9d9105058331
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa2222a8a820211111111105050506aaa80002aaa80005500550055005500222222222828282911551155014101422220000222200000055005500550055
  | 0, 1 => 0x8888222288882223111111110101010002a802a80280028114411441144114400aa00aa0aa00aa1111111111111111002aaa80002aaa805555555550505050
  | 0, 2 => 0xaa00aa00a00aa00b54004401540044000002aaa8282a8285500550055055505aa0000aaaa0000ab5554000141401416208a208a208a2089111444411114444
  | 0, 3 => 0x22222222202020215554444555544444888888888888888d555000055540000aaaa8888aaaa8889555400015150000002a802a802a002a0055005505550555
  | 0, 4 => 0x2222aaaa2222aaab5401540154014002aaa80002aaa82828000000005050000888888aa888888ab54015511540155100002222000022225544000055440000
  | 0, 5 => 0xaaaa0000a0a000015401540154155402aaaaaaaaaa82aa85500550050005000aaaaaaaaa8a8a0a00001555400015556a8000002a8000004444444444444040
  | 0, 6 => 0xaa00aa00a800a8015511540155115402200220022002200555500555555005088888800888888015555555541554156aaaaaaaaaaaa8285555444454544444
  | 0, 7 => 0x88aa000088aa00015510000151100002a8000002a8280001111111115151515aa888888a888888800000000141414148800880088008805555555554545454
  | 0, 8 => 0xaaaaaaaaa0a0aaaa000155540001414000000000002800280000055000000558888888888888a8b5401540140015402aaaaaaaaa282a285544554455445544
  | 0, 9 => 0x2222000022235554444545444446aa22aa22a222a22440044004000400088aa88aa88a888a80154015401540142aaaaaaa800000005050505050505050
  | 0, 10 => 0x22aa22aa22aa22ab5555555555414142aaaaaaaa8a8a8a8d500550055005400aaaaaaaaa2a0a2a15554440155544402aaaa222282820200000111101011111
  | 0, 11 => 0xaa00aa00a200a20001540154055405562002200220222025500550055005505888800008a8a0001555401555554015402a8000002a80004444444444404440
  | 0, 12 => 0xaaaa0022aaaa002354015401500140022220000202000005555550055555000888888888a8a8a8a0000000010101012aaaaa802aaaaa801111115511111155
  | 0, 13 => 0x220022002200220154015401541554000000000000282d555111155551010aa00aaaaaa00aaaa00015400000154000002222020222225511551155115511
  | 0, 14 => 0x88888800888880015554000155540404888888888888a8ad544444455444444aa00aa00aa02aa0311551155115511540220022002200220000000001010101
  | 0, 15 => 0x222200002222000111111111111111000002aaa80002a2a1111110011111100aaaa8888aaaa80815401100154011002aaaa2002aaaa2000011555500115555
  | 1, 0 => 0xa000a00000155541415555620000002200000000005555010155550000aa880000aa884444444444444042a800000280000005500550055045504
  | 1, 1 => 0xaaaaaaaaaaa8aaa95511551155015502aaaaaaaaaaaaa2a5555555511001100a2a0a2a0a2a0a2a155555555555555422222aaaa2222aaa8055555500555555
  | 1, 2 => 0x5544554450405040aaaaaa88aaaaaa895554000155400002aaaaa80282828005555550055505500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x816013040a153140e01308130a312040a30805113080410308040f30e010d308050c3050a0b3080a0930807043050406305040330201003
  | 3, 0, 1 => 0x40201305170a3
  | 4, 0, 0 => 0x81e2c0a42b040e014080a0d2a4080429284080a270040805261d425040a24408050423408220a2140820041d40804011f4081e1d004081c040a4081b1a04408050a194050a180d4
  | 4, 0, 1 => 0x81e160a4050a0e0d408053b2c408370a014052c1d3a40804013943805370e408360135408340a0d4082c011d42b052c0a40804332a432050a0d431302f04408052e0a42d2c0a014
  | 4, 0, 2 => 0x41052c0a408300504408051d0d408052628408402035408043f0a4083e2c0a408013500408050a1840805220a4081a040a4081d002a408202c0a4143d0a3a405370a3a40804013c4
  | 4, 0, 3 => 0x8043527408050a4a42d040e014083005004080401214083f0a0040840352a449480a0940804282a447040a464081a0a004052c0a45408290a444080504434140a2a3a40805420a4
  | 4, 0, 4 => 0x805045040804014f4084e0504408143d0a404011d3a40805370a405141d3a408052c3344905480c408053635408301a04408054d4c41e040a3a408054b0d43808042142b05040e4
  | 4, 0, 5 => 0x8140a2a4080540574082c0e01438040e2a405260a3a456052c0a45505041f420040a3a40805540a408260a0140805161d45305040a40852041d43805043c4085104014043d0a3a4
  | 4, 0, 6 => 0x81b2c0144904481040a002a3a408055c0a44904480f4312f260a4040a5b3a4085a0a59405140a0e40804580140836290a4081a370a408052c2842c0a013a4081a04354080427214
  | 4, 0, 7 => 0x804330142b040a6540864290a40504636240861291d4080504604050a0d3a40804011d40805141d408055f1d408050a5e4080a010d449054811405145d3a408054d354081e040a4
  | 4, 0, 8 => 0x51d003a4080504694083e040a408056839408011d0040867040a43851050440805260a40820040a408660a014081e0a0040504333a408043d0a408053b0440463013a4086129334
  | 4, 0, 9 => 0x805356f408042801408050a6e408040a5b42f040a6d40834040a4052c0a3a4140a013a4086c041d408200a00405140a624086b0a6a4312f041d4040e013a438052c0e408041d214
  | 4, 0, 10 => 0x805730a4082c0a2141b04013a405045d3a4082c014c408050a0d408340a0040805145d40805727140804271d4052c0a0d40540353a405040e7040504283a44913480a4084001354
  | 4, 0, 11 => 0x82c0a27408040a78408420a2a408052c7740805660a4081e2c1d40830042a4312f042840876040a4080504754087404014080504334080a182a408220a2a4080463014312f2c0a4
  | 4, 0, 12 => 0x8051d184087b0401408040157408200435405140a3a4081a041d408140a0142d050a1840805044b438040e014081e161d4081e040142b2f040a408047a014087904014080533004
  | 4, 0, 13 => 0x82c01354081e047f40805045d408370a2a408054b0040805160a4082c1d2a40852040a40805047e408040a7d4080e010040805047c42d2c0a2a408050428438081e04461290a3a4
  | 4, 0, 14 => 0x40a273a405142c0a41e041d3a40830052c40504020a42d052c1d455081e04408040e274081b01004080472014081a2c0a40864810a4040a213a405800a3a40805280040a01003a4
  | 4, 0, 15 => 0x81a040e40804014c4491648014052e0a3a4041d2a3a408040a8342b2c0a01438050e004081b042745305041d408050482405020a0040805140a408055f0a40872010040805371d4
  | 4, 1, 0 => 0x81e041d4050a183a41a040a3a4080a0118405140a874082f04284086c040a408042933408260a2a4381a040e431040a86408360a85408040a84408040a2140401353a40805800a4
  | 4, 1, 1 => 0x2c0a2a3a43005043a4312f0a00408040a274083004014080a0021408048921408610a884080504774
  | 5, 0, 0 => 0x3808050a005080504291d531052f040a50805040a21508052f2c0a50805040a7f5085a050a0054904480a2750864052c0a508050a0100549480a0021508052c0a005490448892158a0805040a52d08040a2a54961480a885
  | 5, 0, 1 => 0x550805040a50805040a87500080401354081e05041d549480a270050805040e1d54905048b1d50008041d2a44905044823508052c0a1854922480a215492004481d5081b040a2a5491e481d0052d05040a0e50805040a855
  | 5, 0, 2 => 0x80514040a53108040a2a500081a040a4490448013950805040a4f54936480135508054d2c0a505040a1d3a5490448332a52d0805041d50805040a2750805040a445310805260a5080568041d508040a011d538081a040a5
  | 5, 0, 3 => 0x494801350052505040a3a508052c0a0e5490522480a500082c0a2a400083005044081b05041d549481d002a50805040a655086104290a508052c290a508040a2a6a5491e16480a5085105040a50836040a0150008050a184
  | 5, 0, 4 => 0x310805041d50804890a2a58c0504480a5494048352a5082f040a0150805040a5852b08040a0154929480a44505040a003a508050401355084020040a52d08052c0a508040a01005494020483550805041d2a54904483f0a5
  | 5, 0, 5 => 0x861040a2a508052c0a2a508056b040a5490448352750008052c1d40805040a6d5081b052c0a5380805370a58d0805040a5002d052c0a408051a040a50840040a2a5380805043554904480121549483f0a005052f040a3a5
  | 5, 0, 6 => 0x805040a465082505040a50504290a3a58f0805040a5495204481d508050a1d00508058e040a50804290a0153108052c0a5490448014f508040a2a3a5080536040a50504630a3a5490536483550805040a335000805370a4
  | 5, 0, 7 => 0x2b0805040a50805040a8650805040a2852d05040a3a508610504335490448272152d08040a015086405040a5086105041d54905404857505040a0e3a500040a2a3a408040a0e01531080504285080540041d5490516481d5
  | 5, 0, 8 => 0x8052f0a00508042c0a2a5491e04480a51b05040a3a508052c0a4c5000804011d44708040a2a50805402c0a5081b040a0150805040a185495a480a59508040a352a500081e040a4493629480a50805041d3a50805400a355
  | 5, 0, 9 => 0x89105040a5410805040a5089005040a549044833015000820040a4496129481d549050448605490448011d508054d040a505040a2a3a50861052c0a5080574040a5080504630a508040a012a50805041d1f50005041d3a4
  | 5, 0, 10 => 0x496704480a5087905040a50805041d395080504351d53105040a3a5492004480a505040a3a62508052c810a5491e480a00508052c0a3a53108040a015320805040a50805040a455000805260a43808040a2a549612948335
  | 5, 0, 11 => 0x80504011d50805290a0054904481d2150805042c1d53208050a005080568040a500052c0a3a43805040a0e54905684839508040a2a21500082c0a014081e05040a50830052f0452d05042c0a50805047a0a54948011d005
  | 5, 0, 12 => 0x840040a0152d08050a00508052c0a3550805040a6f50008050a0d449404801355080520040a5490548356f5380805041d508050a0e00500080a002a4080504370a54920480a005496b480a6a5087b05040a50805040a575
  | 5, 0, 13 => 0x81b050a005080504720a56105040a3a549740448015490504483354922480a2a50861040a01508052c0a015560805040a5080592040a50805041d7f5000805043340540040a3a50805040a88549054872715490448271d5
  | 5, 0, 14 => 0x5140a3a4497904480150805720a005490548330054904480a785550805041d508050a002a50008040e0140805040a6a508040a013a53808052c0a505040a3a2450805140a3a50008051d004081e040a1d50805040a625
  | 5, 0, 15 => 0x80504260a5080504890a500081b0401408040a1d2a5490504487c5086b040a2a54904480157549200448355000805403540805040a705000805042843108050a005491e16481d5491e044801500040a013a449047a48015
  | 5, 1, 0 => 0x490448720150805040a2450805400a0050805040a59505040a013a5380805040e505042c0a3a508040a2a46508042c0a015491e04487f50805040e01505040a353a50805040a4c508040a01355490516480a5495204480a5
  | 5, 1, 1 => 0x805040a1f5089305040a508050a005950805040a0d5000861290a4082f040a2a5081b0504015000805140a40861050a005003805040e43805040a3a508040a002a5080504810a53808040a015083005040a5491b4801005
  | 5, 1, 2 => 0x8040a012750805040a39505040a3a8750008040a2140805041d00508052c0a1d500050a003a408050a000d5491b044827500080a010040805040a71531082f040a538081b0504508040a0185508050a003a549487201005
  | 5, 1, 3 => 0x8040a0e2a5085a05040a500081e041d40514040a3a5086105290a54936480a8554904480a21508050a007150804290a2a5080594040a508052f041d50805040a3c5470805040a500312f040a44904480a835080540290a5
  | 5, 1, 4 => 0x491e04481d5310804290a50008040a2740805400435508050a350054904294833508040a01655
  | 6, 0, 0 => 0x4904480a011d60049044801355491e0504481d6004904481d2a5491b04480a2a6490504480a85649050429481d6000008050a004490504480a216490504480a7f6495a05480a0064905480a01006004904480a27549054004483564905480a35006495a0504480a6
  | 6, 0, 1 => 0x49056b04480a6000805040a1d5494004480a2a6490448890a2a6490504480135649402004480a64904480a01006490504481d2a6491b0504481d649610429480a64904480a2a6a6493604480a016490504480a4f6490504480a276490504480a44649056804481d6
  | 6, 0, 2 => 0x4904480a012a600490448011d5491b04480a0164904480a352a600491e04480a5490540480a356496105044833649610504481d60008052f040a549054004481d6000805040a0054905480a1d006490429480a01649053604480a6490504480a336496104480a2a6
  | 6, 0, 3 => 0x490504480a57649050448011d6490529480a00649056804480a64904480a2a216491e0504480a64905047a480a6002d0805040a549790504480a6490504481d39649050448351d6000805040a0e5000008040a2a400492004480a500080504290a549057404480a6
  | 6, 0, 4 => 0x4905481d005491e04480a1d6491b05480a00649050448720a6496104480a01600310805040a5490504481d7f60049050448335490504480a886494004480a016490504480a6f6000805040a2a549052004480a600000805041d400081b05040a50049480a002a5
  | 6, 0, 5 => 0x8040a014490540480a006490504480a596000805040a3a500086105040a54904480a0135649050448890a600491b04480154904480a1d2a6496b04480a2a600080540040a50049054048355490548720a0064905480a002a6490504480a6a6000008052c0a4
  | 6, 0, 6 => 0x4904480a01276490504480a396004904480a215000805042c0a5490504481d0060049480a01005490504480a716000805040a3554904480a0185649930504480a64905480a0059600496129480a5491b050448016496105480a006000005040a3a44904480a002a6
  | 6, 0, 7 => 0x491e04481d549610529480a600380805040a54905480a00716490429480a2a649054029480a6000805040a015
  | 7, 0, 0 => 0x490504480a016490504480a356004904480a01549610504480a649054004480a6490504480a2a600490504481d5491b0504480a6004904480a2a549050429480a6490504480a006490504480a1d6004905480a00500000805040a4
  | 8, 0, 0 => 0x490504480a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff6310551ef00fe8ff801fffc7e055c21fe551a1002a8d0800000381f
  | 0, 1 => 0xaff4311d51a10000000000ab9423c00080e0551a177017077c1ffec620
  | 0, 2 => 0xfff7f1fffff18801727441ffffffffa3e20ffd1b177ea8d7b86a0179dc
  | 0, 3 => 0x55c21107ffff88d572f447f47c400fa3feee7d1b1000000003800139df
  | 0, 4 => 0x55cbdffffff1883e8ffbbe0013800aa342efffff1ff000003b9f47c400
  | 0, 5 => 0xfa362007fffff83fff8fc1ffec620fff631002e00fffe8f88015468400
  | 0, 6 => 0xfff63f07fff1f82a8d0b81f47fc00aa342e07ffbf8ffffffc41f46c5dc
  | 0, 7 => 0xaa35e007d1b1003e8ff800ab97bfffa362ee0004e77d5728441ffec7fc
  | 0, 8 => 0xfff63ff82e00880000703e000001faa342effffb1f83ffd8fc1fffc7fc
  | 0, 9 => 0x5c0111fffff88fffd8ff95468400aa342ee0000e003ff80001992c620
  | 0, 10 => 0x55cbd1fffff1883ffffc47fffc7e0fffe3107ffff883e8d88000b93a23
  | 0, 11 => 0xfffe3100004e07ea8d0bb9fffc7ffaa3de007d1ff07c000700154685c0
  | 0, 12 => 0xfa3fe01fffb1882a8d0801ffffe20aa3deef80000773fffffc0ab97a3f
  | 0, 13 => 0x1c018000e77c00003bfffffe20fffe3ff82e00f8000003b9fffffe3
  | 0, 14 => 0xaa342007d1ff00d572f7fff47c5dcffffff1d51af77c00000380013803
  | 0, 15 => 0x500bc00551a170017007f8ab97a20fa3fe007d1f1703e8ffb800b83bff
  | 1, 0 => 0x80e002e4effea8d08000b93bff05c01fe2ae5e883e8d8801fffc7fc
  | 1, 1 => 0xfffe3fe7fff1f83ffffff9ffd4220ddde3107fffff82bfd0ffe0b83bff
  | 1, 2 => 0x1ffec620ffffffe7d1f1003ffd8c41fffc7e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffc55d7821d53c0ff1101e707c050fbc55ffe3ddde80f1111e18f83f
  | 0, 1 => 0xa0fc455d7821d53c31e06f400881cf0ff85bd79e3f73fc1fe91ff8f777
  | 0, 2 => 0xf007a4001c02003fe1ffe1e70fc800f805bf803c0017feefc6be07754
  | 0, 3 => 0x50c3811f87fe2ad430e047e07f888ff3ffee781fe223c31f07fe1ff8bf
  | 0, 4 => 0x5fc3bbb879c1f03c0ff1100070888affc7ff879c1f503c00ea94078888
  | 0, 5 => 0xf007800079c3f23fffefee1e00740fffffff87e01ddc00e01015e78fdc
  | 0, 6 => 0xf383e0579e3f203ce0f81e1ff8bfaf3c7e47fe3fdffffffffffe7ffdc
  | 0, 7 => 0xf03fc44501e222000e1110a1f78abaf3c7ee001c22200000001fffffff
  | 0, 8 => 0xffc7bbb87e01ddc00010100180037af3c7ee07801d03fffefef5e78fdc
  | 0, 9 => 0xc0011f863c08ebcf1fb81e00740ffffffff863e0ffff04225990d665
  | 0, 10 => 0xf0c7c1fffffdfdfff1eeee1e707c0ffc7bbbf81fe223fc1eea80180023
  | 0, 11 => 0xf003a07863e0fc3ce1f901e707c0a03c444787fe2ffc01f0115e787d4
  | 0, 12 => 0xf0ffc55879c1f028010001fe7ffc8af3c7ee001c2223fcfff90a187037
  | 0, 13 => 0x50c3811f863e0fc0000001e1ff8ab0ff83fb87801d003ce1fb8bff77e3
  | 0, 14 => 0xaf3c7e4781fe221430e0475e78fdc0f383e07ffffffe80110380000000
  | 0, 15 => 0x5003800579e3f703f00eeea007000ff3ffee079c1f03fcfff90bf87777
  | 1, 0 => 0x3804007fc3ffc00e01001f807770f003aa2861c08c00000001e70fc8
  | 1, 1 => 0xfffffffd79e1f53fffffffff82112cc86b32fffffffebff1fffff8ff7f
  | 1, 2 => 0x15e08754ff3ffee781fc203fc1ee81fe7f7c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 149 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 149 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 149 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 149 then wireAt i else 0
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
  | 5 => 45
  | 6 => 95
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdcb00d7ad99adcbfad4d014096e7e5527e405ff412aa09b8
  | 5, 0 => 0xe12e7098d94b4480d396b553d23e4318c73ab0e4b9556099b68b6fddb448b408a956a925a19e0cc7a0eca4b09e7b792b9ba959c49a7f6c6e9119e46690e3bde68b65553985d3f3cd859803e87f0950ca783c388862e0fd056125490b611279a459d742f4596cacad57d490ed553c767e51f857bd48b25dcc42f2ed2f3dde5ca03d66a3ce300ad86e20ed397f1a3d9d9118e1198a0fa330d30d912a270cfc56fa0c99170a09c6f7a3084ddf3b050583310186c0b3
  | 6, 0 => 0x72ba69b9725c78906db4f8616cd73de56a97b20168cf341767ee39f2661d735d6505540262a5bcad616ad6cd5e5d179659fb86ad586bdc58581a250b558e0723528e114551b8614d4eddb08a4ce1e6e64a8681084a7d491048e9f6c2462e95014563143142a4d7b04236b4083ea55e613d8f87223b0dd745389af75a36fc7e4e36c831cd33c810ec3263aedb2f4a3f3c2e90e03b29fd525227dd5e9b26d2e27b244abdba2374812222dd9ca4226651e722448be92051a90c1f0af8121e20ac6f1dec134318c456a216a637331539161d13756b1e12461eb00fcbd32f0f9f7bc20f0569e00d603d620c99170a0b5e997d06c6225406a460a304e11b640095fe58
  | 6, 1 => 0xe7427c13e718df22d8fc6f02d6bca636d4191629cdb6f55bc5f22eccc429b0e2b6cffbabb5e6587bb28a5633ad36b41ca48f84a6a213004799ffdb2c98029d5f9409aec993dd575c9373b4d790cb0ee88be7ff488b03fdee86d6be7b833f375f8176b97580cc57747dc0ceb27b62296b7b4d420b7b35d1fe797b293a
  | 7, 0 => 0xf9219bcda92b7524a4e5cfac5f32b75e4a759e842957f7c71a38d81415cffa9b12ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x14200100288000405100a0006200801924028521080014071008440a20140900400d020480400030801044020060004402000000040403100000021000801c4030021480004051000180a200480824008000880024401003440220148804400000000018040100a000e2006201c4000203880014071000180e200
  | 1 => 0x8110100080200003044040042880000c9101001002020020440000600808000e1010010820000008404000508080041100001002000032040580051008000e10064990402801008018260100a0480201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x440c2040
  | 5, 0 => 0x7de75c31b6996175955134884503ce30d30b2892061c7185
  | 5, 1 => 0x1c3e5923888361809347
  | 6, 0 => 0xaa7b6a9ec546555a5fb95b6cadf1a99c6569aa91a85671a6
  | 6, 1 => 0xadfc55b2c4a6a1f56c9eaa6f4ad4ae4107e9c2a19fbd0b95
  | 6, 2 => 0x2742f9d09edb55c29d107e7490a9fcdf42caaaca77d0b2d
  | 7, 0 => 0x186486486186186192
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_272 : ∀ i, 272 ≤ i → i < 281 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 272 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 281 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192)) (range_split (range_split z4_208 z4_224) (range_split z4_240 (range_split z4_256 z4_272)))))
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 327 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 327 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 119 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 119 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

def isoMv_59 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_59 : Lower dom_59 roots_59 goal_59 9 :=
  lower_iso isoMv_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (0, 32), (1, 5), (1, 33), (2, 6), (2, 18), (2, 34), (3, 7), (3, 35), (12, 4), (21, 5), (23, 7), (9, 13), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 43), (12, 13), (12, 14), (29, 13), (30, 14), (31, 15), (16, 18), (16, 20), (16, 48), (19, 18), (21, 20), (28, 20), (23, 22), (30, 22), (24, 26), (27, 26), (30, 26), (58, 26), (40, 32), (49, 33), (51, 35), (44, 36), (53, 37), (55, 39), (40, 41), (40, 42), (57, 41), (58, 42), (59, 43), (44, 45), (44, 46), (61, 45), (62, 46), (63, 47), (49, 48), (56, 48), (51, 50), (58, 50), (53, 52), (60, 52), (55, 54), (62, 54)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 3, 3, 12, 21, 23, 9, 9, 10, 10, 10, 11, 11, 12, 12, 29, 30, 31, 16, 16, 16, 19, 21, 28, 23, 30, 24, 27, 30, 58, 40, 49, 51, 44, 53, 55, 40, 40, 57, 58, 59, 44, 44, 61, 62, 63, 49, 56, 51, 58, 53, 60, 55, 62]
def r2sG : List Nat := [4, 32, 5, 33, 6, 18, 34, 7, 35, 4, 5, 7, 13, 41, 14, 26, 42, 15, 43, 13, 14, 13, 14, 15, 18, 20, 48, 18, 20, 20, 22, 22, 26, 26, 26, 26, 32, 33, 35, 36, 37, 39, 41, 42, 41, 42, 43, 45, 46, 45, 46, 47, 48, 48, 50, 50, 52, 52, 54, 54]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 85
  | 5 => 857
  | 6 => 1526
  | 7 => 588
  | 8 => 124
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbecaf3d2bd1cf556b22f4fd3b08673edb06ff9abafb1e124ad1e4ddea82b3b1ea7cd09e5a45051c0a3657d8ca2cfad0aa0251b109ff168af9f8cd3299cb10633993eb840992a77ed97dbd9ae95c418bc933bf97691c8fb158efa7d7b8c696fc38531a91d82c33dcb8048b9347c5800d17bf9b94b7362dafc725383777233ec256f2cc9f6694d663c5a7fdf7357e966b657af8d9955c8812d547551d95404ac87502e08a44c90915b4b31216e4aa1da5e44d009d83c7af62438f5346a378e9d1e306a76b52fe2092429d612a228a9b7f325a954bb219b3780211b743a1da0d4b619eb7b67194623cc149a502e121683fe120e39340843ab360825752e02748263
  | 4, 1 => 0xfe297fecfdf7c4f7fdab66a9fcf4183cfa6b042df71ac741f6b6a90ff4f1901af1657dd6ede2d76fe5250f77e2350d07df719dafdec0f82adaf031b2da769451d73631d5cc27f08dcb01dc3dc8e109e7c70c1646
  | 5, 0 => 0x10edbfe31071a7df104d5d41103324cc1001eb7b0fe9552d0facb1220f615e3d0f570cb80eeac7010e8b3d5f0e5a82c50e3986c40e045ff60dfeef500dc8e38c0d739a930d4e37180d4377c50d06a4350cf0d1b60cd4617f0cd1eb510ccc9ea70c9ae6e30c85cb2a0c5b17ec0bac11f20ab96bf80a9c1a440a34cc5609fdabe4098f083508efc2c408ecb88008d829cb082df63e07999b2907560a760737ae4f072fb3a6070d7cb206f62f10068d4b4a05d62e5904ede9d504d4c6ae04b4232f043a13f3043132e503f70cc8031fea9102d07cc502cc1e3f0274826301e2f1bd01ad1a9401949eec0102317c00a3c32200749b5700479838002285dc001ca095
  | 5, 1 => 0x23cd651e239a7e1823869e7f23655f892354fff62323aebd22c662fb22bdbc952178717c20df42b220a95dfb20954b222069661e20359416202215df1ffa49231f15ae3e1ea95ffe1ea5619f1e1088091e0f9eda1d537e841c86ebf01bd4a6781ba632d31b1759f31b0afa761a9856331a69b8d11a5a13ed19f63ba819e0df0319ca2758198de310198692771974cf92195f936419535068194c68cb18d30f7218703db21807ddd717a1ea3017774358176ac0731714de1716bb69cd1617f45415a70a98158329191574bec61566bb9015063b0814f9d20614d3fb4614ce1aaf14155ce013f93f0d13de295512ecbc9611c14e941159d4ba11388a8411127d63
  | 5, 2 => 0x373daeb6372615bd3620e70335e7871b353bacc034bcde94344308fb338c2d9a332a54e8331df50232f231c432ba0d1c327f1ed73231923f32193ae531fc45933117e20231089ba430d1beb030cca390309e41362fe441c02f8710712f732df82f47c17a2f1f8c962e84034b2e66b5682e32f67f2e0ade932e0abe032d9787fa2d00fe122cf7809a2cd26dea2ca276ea2c4fb5562c1b9c3d2c0f3c572bf8a06e2b644fb02b0c8d382af75dbd2ac7e42229b3f60e2970a2e1295d2b7429415ee92845864a27b816a627748a90267ff580266bed2225f4cde625a954bb25a5a3c0253d068824feb10624e2acce24def2f924ce7da3249c3aed244cdb5823e8a512
  | 5, 3 => 0x4fd6fd0b4fad49bb4ece60524e03ca344dfcb2d04db8a0554d758f634d5a0f344c82c97f4c82236c4c1fd9f84c128d044b98b76b4aa6f808499dc0ba48d876e548abaa474844279a47f8373547c5dfdd475711af472e627f464d862045c9abc44579fc6a455b2a3e4503d45944e79f174490ac034483b7c94428b7d64403953b43d715c543b4a78243b46ec743735a054329a92442f525dc42e9a2fb42787d3f42161b0a41744f2c4133d170403f550d402cbceb40267929401ba3ce3f6c7c433f00f8153efb87803eda624a3e7a0bab3e33c6903da4f8aa3cae4ffc3ca5fb2d3c9c87083a62b09a3a510cbb395abc323910534338ce6e7c3890744337d883e9
  | 5, 4 => 0x64ac3e0e649734b263d17a95635f3e74630ec37d62f35a2e62ccedac62376e5f62179107616ea8de61401db66125c5746114950360e2d26660cafbd55f7e9b515f3681e05f0007765ec7a4e25eb2ab6d5e6683ae5d1092f95cf00b995cc2c1ea5c58a9f55bf9f22e5ad3238e5ac02a765aa948315aa32d1d5a5ff03359ddbf525933c8d05915d0145863a61557e3581a57ab17665716a7e956996be75664a37a55f6a3a455d3880455cb0e9a5502d48f54916be2546bd99a5468cf565455f59d545440a1544da36854493d0c543b0d6c5390dc17537cb8e753623dc25315b1ff52fa0e2c529fb3895225102551b1e420515103cc51081d0850584db15001ebca
  | 5, 5 => 0x74d9424a74c4bdb6748a9b58747a5732741dc80a7408d07b736e583f736d4ab8729718847272982d71994e557172b1b87170e4bc716f9f8e7147b53370c30f9670a80c54707af3427075f6446ffee0056ff49ef46fedc63e6f9f686c6f850a6c6f24025c6ef053e06eef53426e5db94a6e212dc86ddb9c206dd786cf6d84bbef6d8037ed6d30bab96ce204c76c904b2b6c8712eb6c59379c6bb25cd96bad851b6b0d04c56aea72fa6a4173156978f44e69673d9969302d7868ca8f0168b822216847f29568435c1b67e94d2b67c234c367b5434e67a8a824671c5a6e66c107ff669af033666f31c365c164186577d3e36572527e6563145c6561af9f64ebd3f9
  | 5, 6 => 0x85a03a9b8516d95784ed28ce84d6d30884a3879e844a855283d5ca96834e695f82d51c4d829728fe825dde4581d44fb181d21423819b56068144f216812fbda97fd51cd47f7912f77edeea047ed6f6a27ec221e57ead80d07e8b44f17e6e489a7e3c6c397e2718977e21f0017de87c4c7dc270c17dba810e7d7b148a7d1c4c447cd912d77c9f49947c8245de7c76feba7c626e7b7c522eb37c48ba667ad37a147ac43ff67a2f388479e243b379dfa34f7986d4d9792abe2d7920e8c279139ed078f2984d78e4048078abb45578566dde77b3693a77ab37cd7715c4f576f9963976f6f2eb7643faf875e942aa75ca5a2c759a5ecc758b58977573a60b7500497d
  | 5, 7 => 0x9782f87e977e196a9778d53597721c77973595a2970a281d963294e095e5aa2495b1bd769582aa019563df479427c11d9404dcca93df3b7b93b43ef6935279fa93447d27931d1bdf92cb169a92cafaeb925df701913ea5fa912c9846911e967d908b09bb9075be5e9024edfe8ff08cb18fb07bba8f7651818f5fc6368f0dcd1c8e92d2458e3315ac8dbb06648d0d92d88d040ff58c5a7b758c117c998becf4798bd800708b5e7eeb8b41652e8af5c4ba8af148408a30dbaf8a2fed4f8a13b80d896c96f08954d0cc893a8b268915ee91890f8ea18904688988e4f8a388dd3dc988d0535e88cb545c88c8e9e788189dde878e59fc8715d60a8702037386cbbc12
  | 5, 8 => 0xac96f5adac45e4e5ac105cb3aaec94caaa17fd5da97bac08a88ca9cfa86c226fa73809d9a721d893a694ba09a62968e7a6255f07a62400e8a5aad50ca5727278a4ca6808a480660ba446a878a3cb5db2a3b029e5a3aa8697a378d0bca3411189a303778ba29def6ca20bc8faa1f7c6bda1aee747a184c2eba08b4445a03855cb9fc553e29fc09daa9f6b6a619f09d8489e3a8f059d88029a9d5fe5139d51d1289d0f71109cf9e42d9cd358599ca1713a9c367fa09c06c8d69b8d72859b22bc9a9af870fe9ad6558d9ab320c59a9506969a52b6a79a4a77289a4634a09a3ba9ad99a7360699820e939957e669993690b4985cb1b69836e3ef97f01bb3978b3bd3
  | 5, 9 => 0xbcd800ebbcb6d8c7bc25af2fbbfde579bb113474bb0a92ccbb03a4e8ba2c6273ba1f7461b993ed2eb91a358eb8ce6726b846acddb83cb2d4b81d0744b7f81666b7f3985bb7f2deffb793957ab7887718b71e3f50b6fde162b6094df4b5c75a01b5968f1db54cd212b548ad4db4cb8162b4ac444eb4a00561b4694aa8b41e12a8b401eef2b39595b7b361bcd6b35b656fb3315a24b31b334db2c04a6cb2ac50e3b2691145b2620723b204bd77b1fb4d75b1e3791fb1c46e2cb17025cdb0e4dfb0b0b2ae6bb09f2800b06ff9abb0168bf0b015dea4affb5f72afdafb0eaf7ac40caf43b7adaf2d8620ae58ef2cadabd20dad8cca02ad382192acd4c11aacb98db7
  | 5, 10 => 0xd022a71acfee0b8dcfda2212cf8b9a64cf8b8e0ecf7c0609cf5bf1ebceed9a46cee943eaceb8eebbce8909a7cdc0a3a0cd576606ccc108eccc67decfcc3673b2cbda94d4cb636b9ecad5d285ca42f24dca2af3c2c93e8797c928ecf0c9108d6ac8d2d65ac87ce1b9c86426e0c7ef56c1c7da8b3fc7c5ed05c7a5d25bc7a3fd71c67f8a65c564be0ec4bb2898c46d3e57c41c15c5c3149542c2fcfc49c2e69a04c2b46e38c248653ac1dbb5a3c1dadddec1d74e4bc1d21c10c1cb628ac1829317c1584aa9c0edd8a5c0abe2f3c0ab7808c0ab3ce0bfdd1fd1bf7bfad3bf3d5522bf013b74be791dbcbe1eb143bda1c081bd72ae7abd689e27bd3a4be6bceec88e
  | 5, 11 => 0xe46a710de44489ebe3ae23e0e3196d54e2fca550e2fad0dce2ea9e92e200a043e1cd8a30e139c17ee124f32ae0d39e80e05c09afe041288ae019a064dff60478dfe10bb3df5b5251df555d82df456261ded0f4b8de37df38ddda0dd7dd91a39fdd91640add5e2600dd27ea58dcaa3260dc3416b2db5d84c6db3af0e9daf031b2da8fe755da71757fda709161da5ff535d9202417d8aace81d86ddda3d83be59ed827658ed7e97390d7a606e9d71df879d6b6f7bbd63d0df4d637e238d62e6b16d59f4648d4b6a1fcd4a26a77d47e324dd471b0cdd44c6a34d41b5938d41b0e26d3beeb3bd3b550fcd38afbc9d2fc26e0d2dbc4e1d11f460cd0ebdb5ed02a1bfd
  | 5, 12 => 0xf995639ef8af8b0df8877e65f820952cf7ae512af77cd3e9f778ed9df68797e9f686f7b9f5b8581af5a1a199f56581a9f4bef6fef465fefcf40d0339f3cd928ff3b25ef1f2bb2a49f24a66d4f23fec6ef2002eb9f1bb592af18eb63bf1442059efe34ad6efbb72b9ef3e492cef38cb59eea7c4feee1a0642ee0e54ebee014678edf1dc0cedb9bbcbed983b65ed4a0236ecb6f894ec6a6e65eba5a5baeb5177fdeae96b7cead6ee02ea5af77bea562081e9f373a0e95f2066e8dc42dbe8c6f225e86578ece84f6f2fe82f9081e7d50012e7bc5a78e7222657e6802ebde5a70819e59bcb2ce5811f05e570cea7e5657c78e5646ec1e52e42d2e4ecb6a0e4d3fd3f
  | 5, 13 => 0xffbe43b8ff9e53f7ff8433e6ff64930dff472db6ff3e58b4ff1177eefed77c45fec97610fe7807effe6dff10fe5906c3fe3bf77ffddf312afdd01231fcb4900efb88b06dfb764ef8fb625826fae155e1faa7ec5bfa55fd53fa40634dfa0c8a6cf9a7d628
  | 6, 0 => 0xc971cb60c106acd0b9ae2fa0b7a428f0b59d0580b3b94dd0b27e81c0afd07e80af66ead0ac71f740aaabbcc0a8a48360a4cf183099f2284082ee07607e76a3e07c4869a07bfa0c507b4269d07a50bed079fc1fa075940630753bc7f0730633907289f9b06b4774406abbba0069c8f81066f58fa0627f75505f4bc1b05ea3c7f05d755d6056193820558fe92051d60c104ede9d5048c2a4f04749b0104696e18040ada7b03f5030b03defda20396e431038b907303784a49031ad01a02e510f8029ec7700290f9c6026d15df024e524e01c36e6701b5893401535bf800eece060096e48800929bdc008b1cb90082c5ba004bba9d001ed0dd001e21b70019de3c
  | 6, 1 => 0x155b09b9151cd11d14d6589514bd723b14b4bfbe14adea361499318714905fb41444d3cc14155ce01400e10c13b6f0bd13b5229d13953424132664df13240f92131860d812e016d0128c13221269e8631263d1a1123646ce122c3fd4120b509311d9709a11a55af2117c84cf113906d2112a5c0e110c790110a46f281060ae9d104d5d4110316267101c90391009353a1006ed660ff7f81c0fea4ef10fa4de670f9b42360f59a61c0f570cb80f2f97cc0edb3fcf0ed9c0f70e99b3600e4d563d0e4271970dfbfa970dc79fea0dc4f92d0db572730d903fd60d5b0c570d5a08140d34bddf0d213aee0d1548c40d06a4350cd5e19e0cd1eb510ccc35b70cafd66a
  | 6, 2 => 0x1e6877ce1e286c331e262f291e07c28a1d807b4d1d74c9481d7401211d537e841d4b45b11d3aba9d1d187b481cfb29dc1cb741f21c854aef1c46ae051c1e15ca1c18cd131b8749811b0915fc1ad12a751ac0fe7f1a934e2d1a6e364a1a6851a81a53b7801a426aa41a0a081019fc309419fbbd0d19eb9f0219cc8395199edbec194a188d191d6f091903e57918e79a2018e169f218d9311f18b7b51218b4b62c18a6ba12188bb44a186dc487184c814b183914b9182aeed51807ddd717e9c22a17cfe30417cdad091743b2f5173d29c717160cd716eafc6816eae0b9165a2bae1617f454161586bc15db005415d1470d15c46ae915ad3f7f15a88947155c002a
  | 6, 3 => 0x2849a8af2845864a282b32cc28257abb27c5885527b0f9a0279bf7722776662f27357e9e272cb93926eae9fe26dc137426d56a57267d670c2646d08d25f7a9d7255ddd44255011d7253172b0250fcc4624f3e4d724d1e05424b93ae52402d8e523b538cb2369c3652356f84923535051230d430022c3483722bc700322b5f13722a4be9b2268b648224dd7ea21f1f35421dc168d21cc590621a7e86821a2c5e5218e8e60218d3b19212fc97e20d2121c20ba371120a91cb7209e3012202ada0a202215df20129e241f9717071f85813f1f7c7d321f6eae611f65da751f3de9db1f31b0311f292eff1f1e3cb01ef5706a1ede9baf1ed9d2d01e77c90e1e73950e
  | 6, 4 => 0x334d6bee32d6b42b32b75a0a32761b2c32222ab13208571f320051f631865e2631171b5331089ba4310169dc30ef4f6b30e5487730d99d7530d1beb02fbf7ef42fa313142f8944102f474e092f1f8c962f02212b2efc521b2ef4487e2ec58e932eb3c0cb2eaa389c2e8b395c2e851eda2e6731b62e50b8732e25e5672e06e1b22df8d6522dbedffb2d571b7e2d392ced2d2bb6ad2d1b4ed32ce616bd2c8a18612c07ebdb2bb75d132b7e7aba2b591e0b2ae7b5422acdb7932ac7e4222a9ce79d2a70407f2a6208fc2a1bfbab2a154e6429d906c329b01dcf29af3f0a29379af92936136628feeb5128da3cd628d1125b28ba7962289582bf288c04f828722c0c
  | 6, 5 => 0x3fcea3da3f6c7c433f56b19a3f432e1d3f3e6e993f342b303f1383163efa83ea3ef6bd7c3ec415f83e89a6dd3e6a7c2b3e1434f83de4c3ac3da4f8aa3d9ca4723d1477513cdc67903cb9cc6b3c9d70e73c7220d73c617e8f3c53845f3c239b4e3c21ef813bd8dc743bc78f033bc55acc3bb310af3b89f8cc3b871dfa3b77e1bd3b26b3dc3b2452f13ac440343aaea6313a85c8203a642f4939e6afde39e56cd639bb52d43968931b39391c2f3930e35c3923c63c38bfeb2f385854ff3825728537e7433f37c8a0b1377c4b01373687cf36f373f136ce379f35efe04135d4473e357ec52734d24f9134b8d65834345dac339efb4b3398d10c339566f9335089c4
  | 6, 6 => 0x4b30565e4b0c70884b065ef34ab33fa74a9d8d3b4a89cb384a85c1584a5f96c44a4979b74a19834649e03c2549d2d4c949a0b3f7497211b34966bdf5495e4b80495701ee4936f3714911125d48f8874248e13a1f48ae9c5c48869528488689014835fb49481129ee47f8373547ecc7de477fc80a477197394743794847271d114724dfa7471c2ac246f95c3c46c7b67446ba46c6469a6d3d4679ab3d46688d2a45c20daf457830774572507d4548b98b454164c343a420e543851fb9436abd0f432f973d42faf48742e88de942d41377428c082842583938420d5de141e342684172e7f4415a467e4143e076411ac72541120b0b406bb299400affb73fd9d088
  | 6, 7 => 0x55d0881e55b2e2975571cf5d5555099054cf027b544da368543a0c2654348e65540758c55405d9ed53bd218c53a2cd6c53813495536b6af153688a50532816ba5326c76851fe82d451b1e42051a13c43519883e35182df1051530e8e51347e9a511a8dc050ce079f5087c49d5085e94e508025f050726c0250720bd8506d042b4ff3386a4fe584ee4f96a76e4f637eb04f3e39204f35222a4f2f90114f0ef4d24ec0ec624ea825f34e9237d44e7864424e1eafdd4e0a0df84de25d764d7f9c234d7aef7c4ccc84c04cb663c04c9a28ff4c86e9224c82236c4c8109284c6197d34c561fe14c07338f4c00e6b04b9931a34b88d85c4b6f50864b38dfc44b342c14
  | 6, 8 => 0x5ddd5f835d8b198d5d5e87bd5d5587705d54c8775d4009e55d04f9445cf8248e5cce03265ca888eb5c40f70d5bddbb265bc79eb35b9ddb985b98a70f5b9386915b83b6c95b46cc275b17c4555b1492985b0296bc5afeb8c45ad5bcf25ad4a23d5ad3238e5ab50d465aaf1bd05a989fbd5a93b08d5a8fed405a4b080e5a00074459fa33a559cce06b59a04bbb5915d0145914b5f959100d8258dc1f8358cb214758b092a658aff4ee5891969b58527dd55850288858338c0758276e0257e675eb57e3d4685791bc75578fea975725601b571fdeb6571efe4d5705899056d5e72e56a2c5b256651fc85664a37a566104a456460fcc5620cf4755f6a3a455e96d6f
  | 6, 9 => 0x684fc7b3683ef6ed68395bf66811166f67deda4067aedd0b679fad2c67847a1c677ecf4e66f871fc66d6f54a66852cd2660f65036606078c65b5dee26577d3e36564f5676561ad0c6549dbe365489a6b652fdf04651af2c26513456464d09dec64ac5d1b6441c7346422d0e86400f18163f6134763c8982163c348de6321fc6762f82fcc62d83c5c62c8e360628562b16282499e6266cd8062541fa961ece73d61d342e661d15f0c61c9fd34619aae376195e026610ebfef60c0a7f76098e7f3607016a3604e3de8602a4c4f60279b816009a3d25fc68ec35f9a4f405f7e9b515f6af51d5f5ee1335f4ce5575f2789675f0007765ef28d135ec7a4e25e04f39f
  | 6, 10 => 0x74700d76744d29317448748e74286b11741dc80a73c61c6973bc543c73a4637173a191917396a57d7364daac734a43f37303dd8a72eaf8f1729c7bab7276c6c2723b42257223999071df9f9771b993f671882ac2717f0e8f71788529714a43c37147b53371216b3d708537017064e5e9705e44dc700de490700ba97b6f493cc06f4814a16ef476456ecf67276e3a2b856e0fc43b6df537cb6da57d826d9ce0216d5193b16d4720a56cc617806ca387596c3531b76bed54e36bdc40466bba99dc6ad201896aadc7076aad0dd66a3a121a6a1490fb6a10d72669fd2ffd69e48ea469b0b80268e8708268e2672e68c75c8768c3ec9c688e24556886e4236877269c
  | 6, 11 => 0x7f2509b07f1b12217eeca7aa7e8423457e1817207e00a0077d9e41877d8e4cae7d846df57d7c68cc7d518b7b7d00d44a7cf611e57cd2ff007c7436897c66bd687c55b44b7c522eb37bdf6ba87bceb1137bc8db6e7b448e967b13a0117aee64587ad4d5147abcb24b7abb7b027aad7d137aa34fa07a9403da7a41a5697a264f727a16946979c9ae87798e9ad379821806797f20cc796e4e2378fce8bd78be11c778b543c378b324b578b2998f78a2fa067885e4ca78566dde782415f177bffda577b4a9e777ab37cd7702cb877690fcff766868ca7643faf87603a2dd76032ef075de1fd275a1bd3a759aac767571c378756a7fe1751e7ce674d0b2fd74b4362d
  | 6, 12 => 0x8a2fed4f8a250b278a158aa589b59bf6897ec0a48970b02589101d5888fc732888ddd93288a53e328896d605881b872888161fb68808fd4d87dcb6ce87bcd8a187542bf28721fe998715d60a8704097f869f474c868ee8e8868e13238665b59d862d23ec861f271985d176c185c58aa08585557b857d88c284acfa32849e6070847e0887846f4713846044268447720883e373f483bbb4a283b5bfd383a419b483971e428358b14082d111a082ccbd1782a99cb48283aa0a820164ad81fd097481f0b95e81ede3ed81d2142381cf208781bac0ab81aaedcb816bf7178154ee8d81505e14812fbda981249fb980efe9d0803f5ccb7fc1dd607fb074827f9daf79
  | 6, 13 => 0x9533cff7952331d894ee288994e2d4cb94de65e894ced91a948be1f19453f37e943b0dc89436d24793f78a779397c7d593613156934ef9959305bd9992ff862792abb51992a5cde79291b3089258a097921a1e1c91e27cb691e26111916e1ce6914de130913ea5fa911538f790f4474d90cf084190c54a9990c4d06190899b0b9064f8ba904b818d8fd8dc358fae024b8f9d9b3e8f20ef4c8f014e698eb781a98e831ae48e681c778e3dfda68e2538da8e24a0388e1e280f8d18e0d48d10b9128cafd1808c96ddfb8c88f5dc8c5336078c44db878bf8fc788b8df5d78b88d9608b49e7ec8b42b8588b1fea798b118de18af148408aee26a58ad3a8668a520dbb
  | 6, 14 => 0x9e2ae2fd9e0838799dcf45559dbf01ea9d99bc559d958a429d0fed5e9ce631189cd7305c9ca1713a9c3bb8d29c213d4e9c0200249bcb50149bbe51069b9f7fa39b8d8f5d9b4cfcdf9b308ca89b22bc9a9b15ef4f9b1403729a80363d9a6427529a56185c9a243cc99a0e3ed29a0203ea99ead3dc99e1280f99e1076f99a51070996ed2ce994ebb8c98feaada98faf9c898f7065298c5f6c9986e034298542fb09852e05e9850bf0e982627229802fff897f9b7f797e75159977c69c5975a3a389729010697155e6e96eec7f496e3c84d96e2d6a496d3ee7496cdd80f96b042ea967fd17b9676bdd8965e314c962feb1b962abc7d961bbb7b95e13462959e24ce
  | 6, 15 => 0xa8aa0a20a88e287ea87c2ca2a8135afba80963d5a7fed1d9a7bd391da7ae6294a7638755a743b589a7190033a70110a7a6ffcd9fa693db2ba66c36aca6537cf8a64b4425a6195130a60c0416a5b01c01a5a36a21a59c2f99a57a56dea53db02aa4ff2880a4da7680a4a38ee0a47c35fea453a25da446a878a42c206ca41ea609a3e89868a3dfa0d1a3b029e5a3a9e44ca3a79007a337de96a2966080a28cf82aa281a066a2243d84a21c248fa20721b9a1d4a1e1a1bf602ea1ad6452a19b5175a184c2eba179091aa1118ce2a1023bcca0cc32a7a0b331d5a0a6d1ef9fd561279f7cbbed9f1ee4429efd4b6b9eb1c3b39e88dbcf9e645df39e41e90a9e2b560a
  | 6, 16 => 0xb33672d5b3096afcb2ddc8bdb2c5c32ab2b80b50b2766a67b2631a54b256a4c5b22ac461b20ece36b204bd77b1e8a4efb1b76dc8b1821e62b134c3d0b10e0b6ab0c5f2b9b08f5c3ab04cb4c2b03ee8f2b0168bf0afee7440af735742af19ce49ae952ea7ae758c43ae6211a5ae4a7ac2ae3bd6f3ae148978ae0fc952adaf5616ada33f92ad79d6c2ad6b0fe3ad2809dbad0f964dacf418f0ace904a3acd4c11aacb222ccac9c7712ac487364abf2ec2cabf1193aabc0d908ab8c5949ab79eb24ab00158baa878a9daa0f1b84a9ff52bfa9e7c0a3a9e1eeb6a9c34da8a99e7660a95761d9a93c504aa8f33d3da8e1efcca8da9e93a8d784baa8bc20bba8ad78d5
  | 6, 17 => 0xc0c8a325c03dd363c0304d03bfc48b64bfabd146bf9925d8bf7427cdbeb2e4acbe2901b3be18c41dbdfbee3dbde12a9ebd8764f4bd640907bd22003bbcd85068bcadfc86bc25af2fbc009a10bbe62c30bb17b17dbaf34224baedc546bacc42f9baabe07fba61e045ba344baeba076ce9b9eb85acb9b9732bb9a149ebb99b69f1b971d2ffb95a3457b939defcb9345d97b9219458b8cdaa87b8ccf653b8a03c6cb895c457b859a15eb8422e56b830b63eb82ff680b7c3317ab78eabffb7346394b6e5261ab639725eb62924acb62740aab5ec34f0b5a217e4b59d72f5b552a5b1b52f3414b50ea724b4cfa3c7b4cb8162b4be0ec1b4b1f83db4648758b455e689
  | 6, 18 => 0xcbbb73a1cba54ccacb3df436cb149ee9cad3daefcad21ec8ca9a3010ca996fe6ca6f2940ca42f24dca4162b7ca3128a9ca060611c99ae8d1c99a7269c97e789ac97cb6ddc91c28a0c901e38cc8fc9d3ec8f81befc8a09265c8490763c82ef361c808b95cc80337f7c7c341f4c7aa4e09c79ab766c71cd254c6fb397dc6e6d9a1c6861cd4c66a7b2ec65bd69fc62993e9c6101ab0c59434fac57ea2d6c520d88dc4c9c86fc4ac1d3ec4a91124c42f3b8bc418c0a0c3e70913c3bd291ec3aa604ec373b7dfc31b6d4ec2f454eec2d13f67c28496cbc248653ac1f14cb7c1be3d9cc19931eec18412e0c1639ce6c1501ee1c14ca99ec14af2a1c116c34cc0e21055
  | 6, 19 => 0xd71a950fd679fa26d6505c46d64868d4d626af0fd5b5b401d5784453d53e203bd52de87ad4b820abd43907c3d400665cd3f15613d3d5744bd3c3ae6ad3beeb3bd3a45137d3929f78d34a4105d34a1861d311f011d30cfbc3d30237ffd2fedef0d2fe039dd2dbc4e1d2d042c8d27153c9d25917e3d2343544d0fc5eacd0f7794cd0eb9a6cd0cfd8bdd0b017a7d0a52e17d08d17fcd08a97e1d06a1081d0676d1ed00fc955cff03d73cfe13c37cfc6f50ccfb59255cf8c8997cf57c00ecf41a39bcefdbbb1ced7a0aace936771ce3e40fbce364cb6ce2920b8ce234d19ce159adbcde5921ecdd4fb47cd307bdeccf1adb1cc7941fccc6bdc82cbfe4318cbcb4bb0
  | 6, 20 => 0xe138ad03e0cb9899e08bd505e0653b5ae00559badff8df00dfc11f8cdf9c02f7df8d21efdf45c79ddefefd46dec312ebdebf17d3de7ed0daddfc3b21ddf2ec06ddeed78bddd4e619ddc4156eddc02c04dd8e95e3dd3dd77cdd380397dcff0435dcb754c9dcaf1bf6dcaa3260dca882bbdca4ee2bdc6779cfdc62756adc5519fcdc3ca125dbe10f90db7d03c1db64790ddb627bb5db5ebf22db4afff9db36af87db2f4836db2a1921db000ebedad26715da74b106da6167c8da411818da0cbc48d9fe9065d9f3627cd9da453bd9adb9dad95682afd936c7ebd8d5768fd8d4e071d8c3e0cbd898d717d895e1b2d88d4a4cd7ec6252d78b54f1d7877a42d770182f
  | 6, 21 => 0xe9a76ce0e96241dbe9620019e95905e4e9412e16e93b18c0e914b15ee90bb9c7e8fd41dfe8f9cc71e8dc42dbe8d5fd42e8cf0b1ae8b1ef4fe89881cee7a6f055e79d5424e75a9d55e7267917e719aba5e6c913b5e6aca37ee69c8659e686025ce6551cb9e6438771e63776d5e621ee9ae60db5f1e60a4750e5bd2872e5bb9c4ce57576a5e570cea7e5646ec1e55d1e45e4ecb6a0e4dbd7d2e4ad691ae49d4e8ee497e71ce48eb49ee4875e50e486db7ae41eca4be41ca004e416cacde31d8fb9e2f8809be2f5e4d9e2eb1ae0e2da6dfce2c5d54be2aa5d26e2a51962e291c940e283b555e24a4d39e238ddafe1da4822e1cd8a30e189c923e167f88ae1573fcf
  | 6, 22 => 0xf47b7f5df3f7ad46f37e6d14f355b5daf34d1191f333dd1ff2beae2ff26cf2e8f25d1521f2517976f23baf43f21ff3a6f20d289ef1f04d39f1ec21e0f1e5a6adf1c75afbf134e7fef11f80f7f1085196f0a78478f0928e39f0803c49f0738d0deff919bcefe71de0efddc3c5ef9e0ad3ef328f5beefa8a0feed3f791eec6db6bee695600ee5bb773ee59302aee0e08c2eddd1242edc3cdc9edb87e5aed983b65ed94bb07ed5d1ba7ed30a745ecf51ff0ecea9963ecdc3e29ec7ffa19ec4afed2ec426210ec2ae637ec252474ec15c251ec1421deeb775d1beb574b9ceb5177fdeafe6ff3ead6ee02ea9d0775ea6eefdcea635a9bea61efc4ea57ac0ae9c82f88
  | 6, 23 => 0xffff6204ffac6e55ff730160ff4091edfefcc1dafec106cbfe5906c3fdff891dfddf312afd9231e8fd7ab61ffd76c436fd33849efd258c9cfcb4900efc5dad64fc17c780fbc76272fb845779fb7d4566fb3f99a3fb3b3221fb002611fafccd02fabdbe47faaedf71fa9e0897fa33ea55f9ab227ff997fd02f990a04ef98a3c5bf97bab93f8c931a7f893a103f87f149bf8628bcbf84d177af82e39a2f79af572f714bde5f70ff152f708701ff6d2b628f62a7e21f603a173f5e49298f5a945e8f598273ef567e8d5f55adbb3f50cdf3bf4d28674f4bef6fe
  | 7, 0 => 0x1aa0324719d225c919c5490d19324a89191d6f091915363618f592971843d43e1801f3e215befc291599514b1596297714f30e02147387c8140984d713c54b9e1394e103135539ae134f660f122391de11a55af2113906d210d730f71015648f0fcc143d0fc822400fa70c4f0f9b42360eaa91900e2434e50d5b0c570d4225d50d0598da0cd666ff0bdfcf570af66ead09d8363409a8fcbc0918ed4008dc447b08a59c0c0883333907fd585d07b67af8072330e40682030e0613f482058bdce5055c65f904ddb5730487fdd203defda203885fce034aa84a0328073302b37dea0292bb61020a349501dfe0b301b5e9c101745d520170c4fd0118105d00252651
  | 7, 1 => 0x32f5b1f632c69f343208571f315708a13146060b30f7404c30a941483052fe462fa31aa92fa0d4092f953ec82e6d470c2e64a2be2e25e5672de3d37c2dca65fb2d3ed93b2d1b4ed32cebd7e72c4b8fd22bb7e6892b3f9a1e2aa75ad22a9ce79d29c9cb4929b3774628d253ff28a100292865ca992849a8af283cf19e282499912764f6a526faafec26bbad5026acddf8269e484925dd1f3c2585020a253172b024cde7242430e17323f1c54523b0b50722f2103121e938f621e1002321dc168d21d6d258218e8e60205b9ea0202c27b420044b421f97ab231f72fc451f35d51d1f065e311e68ac181e018f851dc7c5df1dbf2e791d187b481ca1fc5c1b824073
  | 7, 2 => 0x539692de53796f33531fef345270c95b51e1ba9751c335ac513c83c3502920de4ebccc0e4d194e6b4cd1a6274c54b8914bce73ae4b602ff04a4979b74a1a02cb4a000a0d49a0b3f7499b5245493ad8d147c2ddf347a9e230477a6b444767d86045bd00e6449f1a564428dad043851fb9430b4a204251a5924189434940a95e5c406bb2993fedf1ae3fe0c39e3fcfecc43ed0ea0a3dab2d913b5697173b2d17ab3b2452f13a99cd023a8b1ece3a046aa139ad638a396c1e0238c6d12338879a073865c14c3722316636fdae8b36f373f136a6bde5364b444f35d968a535c4726635854359351336d634ca23c9346473883453dc6a33f8bf983396d7d3338b1457
  | 7, 3 => 0x6c1cce2b6bb84cbe6b78b4ba6b42c7506b298e046a89f63a6a41b0736a03c48167d6a2c8679a9a756704888066f871fc6661adab6603f649653f1a1064b7656c64914d0c645547f564218960639a5bfb6354852962ac9443628562b1627d29de62379a1b622d0e096212d1d461e35ae861b72f1c6111d098605643115f6e839a5ef89c8b5ed0c0195e7bfcba5e4f53365de69a595dd2d3085c6f0df45c47f1045bf232ed5b4439165b1d97f45af083df5ad4a23d5ab984325a4eb54a59e7d23659cb15b458c7185158c4e9a958527dd55809b331579bcc9057682afb56ae68fc56651fc855f6a3a455b2e64e5529dc4954ad17135485bf1254617bf95405d9ed
  | 7, 4 => 0x8d18e0d48d055a1f8c5336078c2575328c20befa8bc686338ab57f0a8a7a9db888d605128896d605882cd8b4881a72168758e2ec8646e01b859d96c685537582849e6070848895c78428a1a983c72d64839695218346192582d3ab0482d111a082ce889f819e39cd810ac0a17f610ec77f18940b7eed37017ed3d5407e6b005c7e62c7897d846df57d19276c7c7b7a9a7ae4d66e7968bd15796641d978d0df7877e373007786b7eb77540ede773a3b4c77323623762d82d27613fad17603a2dd7531092b74ee314e7479323673e5a4f8731a6fdd7276c6c2701bd5f26fa224ac6f41675a6ef74a4e6ddd192e6dc766ec6d7b8cdc6ce2ddcd6ccddb9f6c5e9d66
  | 7, 5 => 0xa6af5257a640a41ca59c2f99a57a56dea453a25da42c206ca3eecd4fa35d242ba30f43b0a2b73283a2906beaa23f937ba2243d84a172db3aa0f982e0a0cfbfc5a0afcfbfa001d5e89fdb34c69fc594ba9f7721049f31eb719e469a269e41e90a9e0b84d09ddc0de49d185a189c4b17439bd4a9df9b9f7fa39b56d6949b22bc9a9b0dc3879adefb8d996bf053989a6e7d98542fb097eae5e996e3c84d96cd5539966662c79627bd4c95fa2095959ee858954dc61294b0e6ca940e1ac693da0a2093c41c0193aa486f9350940a92acd3a992abb51991e27cb69132cadd90c54a99903e54b58e902fad8e831ae48e42f68a8e0d53158d9b7b118d75c1f58d46887d
  | 7, 6 => 0xc232b877c2222adbc18412e0c11841fbc1009540c07672c3c000ee0abf487896befb92b4beb104f9bde508e2bde15cb9bcec169bbce0c2ddbb35131dbae3634eba9c640eba506113ba4979abba0fc60fb9e04f23b97a58bbb8f2355fb8c2be73b7cb2e05b786c730b7346394b6b0f2bcb60a54acb5902909b494cc0db4265a72b36c0fb2b341a868b2d19678b2adb88eb1f7fbadb1d56b86b0ec7e09b0bb30e6b05cf064afdef203ad81abe0ad5780c7acda5f30acaae844ac1488eeac08d977abc22552aa939139aa74b361aa452991a9fcb6e2a97dc312a94ee9dea94e4c26a927f774a7d51bdaa7ae6294a76e49c3a73b7a4ca7190033a6c1f91ca6b9c049
  | 7, 7 => 0xde2712beddf7daf6dd9fe76fdd8613dddd82a33bdd580b4fdd2b9c24dd193586dcb8b750dca882bbdc62756adc47429bdc20ac21dc05d2a1dbf9f105db61cf48da551605d9800c74d8c3e0cbd88d4a4cd84aa2d4d8316a54d7d7b214d7695e90d71460e3d5f72ec6d3571d07d25917e3d24ac501d1c2f6f1d176bfb4d146790ed125156ed0ba0ecdd017bf64cf41a39bcefdbbb1ce396914ce2e5755ce09f228cdc8ba32cd4803e3cd3eac80cd3ae17acc86101fcb8af2a1cb584200ca7f8e78ca65291ec9795635c9669813c8c9026fc884ca36c818ca2dc7db80e1c7b58e37c72eeda1c71fc81ac71cd254c6fb397dc65bd69fc4f3c18dc2ea7347c23e0b7e
  | 7, 8 => 0xfb87ebcbfb6b568bfb36497fface30dafa0187f4f7a84e94f78f334af578cdb8f51a8d36f3c3e101f3b961b3f3a77070f36b5934f33be248f235d71ff2151d99f1e406f9f17aa4eff0be3d76f00d3ab1ef19a4d0ef13d2e3eed93b01eeb65aabee894606ee686940ee2781fbee1f5633ee0e08c2eddbee4ded4aba4dece046c1ec4ae460ec2d299dec2be695eb9e1ad9eb7f95eeeb775d1beb59be8deae2002eead54e4eeace13c6eaac3b0be98c4f0ee914b15ee81ac0fde74e08bce73905e6e6cd35a2e6aaed47e6341ff9e5df4acbe4aea01ae366fcbfe35cc72ae1abf79ae0cb9899e0401c68e015536edfe7804bdfb21a6adf4022ffdf1cb809df130c3c
  | 7, 9 => 0xff66ac41ff361f43fecd62e1fec782e7fe9debf5fe4dad4efe36be7afe163ecffdac2316fd10f4f7fc170a47fbebc18a
  | 8, 0 => 0x85db4289859d96c68402ce37805efbd880506be77b775d457ab7278679fc07f67985c097773a3b4c7584e273739f2b39724767c97217f0dd6ee55b736e04382c6d97aec66d7b8cdc6d6ed5cb6c96dad26c26c8e26bd02c766b093832655e0be16438425e5ef162035e4f53365e471a635b94c5e55ac80da45a24f22f58871ddb52377d075111b384502287a34d2f3c8a47e5621743cfd02242de0743411da5b740b9cff8400015073cc11777386dc67533e83ed833513a60327c9e7a315f0dca30b17a1b30a9414826dddbc7257200952547379b2358f6eb212bd5321dbf2e791d76bbca147387c81429d4a710bcd6ce108a262d0f970d4b0db6ae6307540f08
  | 8, 1 => 0xff123350fdf4a2a0fc607c8afb3c38d9f9c0e503f8037aa5f1dccc71ef2e9b0fed070007ece046c1ec4ae460ebf3dd49ebeba476ebe13684eace13c6eaac3b0be50d18f3e03fa7b4e010dfbadf3251a6dd8613dddb2c04c2d9e2caf7d71460e3d5f72ec6d272a173d24ac501d14cd7f0cdc8ba32cb78c448c8f91191c7ffc3fac492f2f4c1ad5ec7c016ba9bbd15572dbb5f66ffb7a2dfb8b4236344b0e465b4aa70fe3da9536d8da7de7870a7697e48a643b4c5a5825c07a42a80b8a304b735a04f7c21a022680c9d3b975e98c8770b97a2ad8896f519d9966e67f0955b050b91869cbe8cac4f71878389bf86bb2776
  | 9, 0 => 0xf9554771f61649e1eab44034c0a94172b749d50ab158ad0fb03b1c5fa423463062a89ff73ef2c930245e6a9c17a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaffaaaaaafffffffffff0f0f0f0eeeeeeeeeeeeeeee00ffff0000ffff00ff00ff00ff00ff00ccccccccccccccccaaaaaaaaaaaaaaaa0000ffff0f0ff0f0
  | 0, 1 => 0xaaaaaaaaaaaaa0a0ffaaffaaffaaffaaffff0000f0f00f0fccccccccccccc0c0ff0000fff0000fffccccccccc3c3c3c30000ffff0000ffffff0000ffff0000ff
  | 0, 2 => 0xffff0000ffff0303ccccccccc0c0c0c0aaaaaaaaababababffff0000fcfc00003333333333333333ff00ff00ff00f000aaaaaa00aaaaaa00000000000f0f0f0f
  | 0, 3 => 0xff00ff0ff00ff0ffff0000ffff0000ff00ff00fc00fc00ffccffccfcccfccceeaaeeaaeaaaeaaacc33cc33cc33cc335555555555555555ff00ff00ff00ff0f
  | 0, 4 => 0xcccc3333cccc30300000cccc0c0cc0c00000cccc0c0ccccccccccccccccccfcfff00ff00f00ff00fcccc3333cccc333300ff00ff00ff00ffcccccc00cccccc00
  | 0, 5 => 0xaaaaeeeeaaaaeeee0000ffff0303ffffcc33cc33c333c333ccccccffccccccffffffccccfcfccfcfff00ff00ff03ff03ffffccccfcfccccc1155115515551555
  | 0, 6 => 0xfffffffffcfcfcf0ffaa0000ffaa0000eeeeeeeee0e0e0e0aaaaaaaaa8a8a8a8eebbeebbeebbeebb0033003303330333aaaaaaaaaaaaafafff00ff00f000f000
  | 0, 7 => 0xccffccccccfcccccffccffccffccffccffaaaaaafaaaaaaacc00cc00c000c000ffff0000f0f000000000000000000f0faaaaaaaaababafafccffccffccfcccfc
  | 0, 8 => 0xfffffffffffff0f0ff00ff00ff0fff0ffffffffff0f0fcfc0000ffff0000f0f00000333303033333ffff0000fffc0000ffffff00ffffff00ff000000ff0f0000
  | 0, 9 => 0xffffccccf0f0c0c00000000003030303ffaaffffffaaffffffff0000ffff0003cccccc00cccccc0ccc00cc00cc00cc00ff00ff00fc00f0000000ffff0f0fffff
  | 0, 10 => 0xffffccccffffcccccccc0000cccc0000fffffffffff0fff0ffff3300ffff3300ff000000ff000000333333003333330000ff00ff00f000ffff00ff00f000ff00
  | 0, 11 => 0xccccccccccc0ccc0fffffffffcfcfcfc33333333333330305555111155551111ffffff00fff0ff00ff000000f0000000ffffccfffcfcccfccccccc00ccccc000
  | 0, 12 => 0xff000000ff3333000033330000ff00cc00ff00cc00cc00cc00cc0ccc0cfffffffffcfcf0f0ff00ff00ff0fff00cc00cc00cc0ccc0000ff00ff00f000f0
  | 0, 13 => 0xffffffff00000000f0f0f0f0f0f0f0f0ff00ff00ff03ff00ffffff00f0f0f000cccccccccfcfcfcf000000000c0c0c0cff00ff00ff00fc0000ff00ff0fff0fff
  | 0, 14 => 0xff00000fffffaaffaaffaaffaf333333ff333333fffffffffffffcf0f0ccccccccccccccc000000000000f0f0f00ff003300ff0033ff00ff00ff0cff0c
  | 0, 15 => 0xcccc0000ccccffff0000ffff0f0f000000000f0f000000ff00ff00fc00fcfffffffffffffff0000033330f0f3f3faaaaaaaaababaaaaff00ff00ff00ff03
  | 1, 0 => 0xff000000ff0000ff003300ff0030003300330033033303ff000000ff0f0f0f00ffffff00ffffff00ff00ff03ff03ff00ff00ff00f300f3ccccffffccccffff
  | 1, 1 => 0x55555505555555ccffccffccffccffffccccccfccccccc3333333333333f3fffffffccffffffccff00cc00fc00cc00ffcc0000fccc0000ffff00ffffff00ff
  | 1, 2 => 0x333300003333fffffffff0fcf0fc000000000f000f00ff00ffffff00ffff0000ff000000ff000000ffff0000fcfcffff0000fff0000000ff00ff00ff0fff
  | 1, 3 => 0xfffffffffffcfff0aaaaaaffaaaaafff00ff00ff00ff00f0ffffccccffffcfcfff00fffff000ffff00ff00ff0cfc0cfcffffff00fcfcfc00ffaaffeeffaaffee
  | 1, 4 => 0xffccffccffcfffcfff00ff00fc0cfc0cffff3333f3f33333fffffffff0f0ffffffccccccffccccccff00ffccff00ffccfffffffff0fff0ff3333333330303030
  | 1, 5 => 0xffffccccfffcccccfffffffff3f0f3f0ff00ff00f300f000ccccffffccccfcfcff00ff00ff0fff0cffff00ffffff00f000ff000000f00000ffffff00fffff000
  | 1, 6 => 0xaaaaaaffaaaaaafaffeeeeeefeeeeeee00000000000f000ffffffffffcf0fcf0003300330033003300ff00ff0fff00ffffffccccfcfcc0c0ffccccccf0c0c0c0
  | 1, 7 => 0xffffccccffffc0c0ffffffccfffcffccffcc0000ffcc0000fffffffffff0f0f0fffffffff0fff0f000ffccff00ffccff0000ffcc0000ffccaaaaaabbaaaaaabb
  | 1, 8 => 0xfffffffffffcfffc00cc00cc00c000c0cccccccccccccccfffffcc00fcfccc0000cc00cc00cc00cc0033333303333333ff00ff00f303f303ccffccffc0f0c0f0
  | 1, 9 => 0xff00ff00ff03ff0fff00ff00ff0ff000ffaaffaaffabffabff00ffccf000fcccff00ff00f000ff0f33ff33ff33f333f3333333333333333000ff00ff0fff00f0
  | 1, 10 => 0xfffffffff3f3f0f0fffffffff3f0f0f000000000030f030f0000ffff0003ffffffff3333ffff3030ffffff00ffffff0ffffffffffffffcfcffff3333ffff3333
  | 1, 11 => 0xf0f0f00ff33ff00ff33ff00cccc0000c0c00000ff00ffccf000f0c03300330033003300aaaaaaaaaaaaababffccffccf0c0f0c0ff00ff00f000fc00
  | 1, 12 => 0x3333330033333000cc00cc00cf0fcf0fcc00cccccc00cccceeeeeeeeefefefef00ff00ff0cff0cffccccccffccccccfcffffccccfff0ccc00000000003030f0f
  | 1, 13 => 0xff00ff00ff00fcccccccffcccccfff0000ffff0000fffc0000333300003030bbaaaaaabbaaaaaaeeeeeeffeeeeeeffaaaaaaaaaaabaaab0000ff000000f000
  | 1, 14 => 0xfffffffff0f0fff000ff00ff00fc00f0ffffff00fffcff00333333ff33333fffcccc0000cfcf0f0faaaaaaaaaaaaaaaf000000000f0c0f0cff333333f3333333
  | 1, 15 => 0xccffccccccffccccffff0000fcf00000ffff0000ffff0c0cff000000fc000000ffffcc00ffffcc00eeeeeeeeeeeeefefff00ff00fc00ff00ffccffccffccf0c0
  | 2, 0 => 0x333300003f3fffccffffffccffffffccff00fcccf000cccccccccccfcccfffffffccfff0ffc0ffff0000ffff0f00ff33ff33ff30ff30ffff0000ffff000f
  | 2, 1 => 0xff00fffff000f0f00000ffff0000fff00000003300000033cc00ffffcc00fffffffffffffffffcf0cccc00cccccc00ccffccccccffc0c0c0ffccffccffc0ffc0
  | 2, 2 => 0xffccff00ffccff00000000000f0f0c0c00ffffff00f0f0f0ccccffffc0c0ffff0033003300300030fffffffffff0fcf0ffffffff33000000000000ff000000f0
  | 2, 3 => 0xcccccccccfcfcccc0000000000000303cccc0000cfcf0000ffff0033ffff003300ff00000fff0000ff00ffffff00fff0ffff00ccffff00cc003300ff003300ff
  | 2, 4 => 0xffff0000f0ff0000000000000000000f000000ff0f0f0ffffffffffffcfcffff3333000030300000cccccccccfcccfcc00ff00cc00ff00ccccccccccc0c0cccc
  | 2, 5 => 0xffffff00fffffc00ffff00fff0f000f0fffffffffffffffcff00ffffff0ffffffffffffffffcfcfc00000000000f00000033333300333333ffffffccfffff0c0
  | 2, 6 => 0xffffffccffffffc0ccccccccc0ccc0ccffcc0000f0c00000fffffffff0f0f0ffffffffccfffffcccffffffccfcfcfcccccff0000ccff0000ffcc0000ffc00000
  | 2, 7 => 0xcc00cc00cf00cf00fffffffffff0ffff000000ff000f00ff000033ff000033ffffffcc00ffffc00033333333333033300000000003030000fffffffff0f3f0f3
  | 2, 8 => 0xcc00ff00cc00ff00ffffcc00fcf0cc00ffccffccffccfccc00330033003f003fccccffffcfcfffff0000ffff000ffffffffffffff0f0f3f3ffffcc00f0f0c000
  | 2, 9 => 0x33003300300030000000000000030003cccc0000cccc0c0cccccffffc0c0f0f0ccccffccccccffcc000000000f00000000cc00cc0ccc0ccc3300000033000000
  | 2, 10 => 0xff000000ff000f00ffffffccf0f0f0c0ff00ff33ff00ff3300330000003300000033ffff0033ffffffccff00f0c0f000003300330f3f0f3f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6860040140b80c2c1540a00c1401403020021340680c040140900802004030082204401004081040680c040f407008020040680c180140302c040140182802094030200407403014020440180802004
  | 4, 0, 1 => 0x1804002640b80c1401401804002540f028022140680c480140f08c0a0140308802214030800204401804260040f014021f40f0741401403070360940684804014068380401403068020940300832044
  | 4, 0, 2 => 0x3020041140300c5e2e4030785a01404008021040302058014158340601401004420040f0a8140140f08c041940188802104030200a0141480c020040f008321f40680c0213403078382840300c4e014
  | 4, 0, 3 => 0xf070361040f00c14154068080221403004260440f08c0401403020041940f068021040307836324018140200403050062f40f0c0140140680c043140f00c14194030c04401414834060140300c44194
  | 4, 0, 4 => 0x1180802094018081e0040f004261f40183002004010043e0940f00c6a1540f038140140f00c14344030384401403020040141800802004018083200403020400140680c0a01403078660140307834194
  | 4, 0, 5 => 0xf08c02134030d804074068c00401403050601b40680c04194
  | 5, 0, 0 => 0x238ec8c0200a8180401108b9400060f0703684501808024450300c020921a908060200841400030100400806209000401503078063f00a8183c3e1e80940c1e1e00464a3b01004423a50307806021ca8183c301c00546e1e1808002a010988412105
  | 5, 0, 1 => 0x3150a60109a8183c011089548e3b0600442a060f004a42150f00802510828182816008854a0020082420a4f0f00c024e5030789a0203a81898030100543c032580420a060a0c09401503050920200a87860010984148e290180490a1e1806c04105
  | 5, 0, 2 => 0xf188c2010829783c120b00548e3b0e80802a0601004c00952f078605f00a97860160082540c1e01804baa0601808b80952396cb40200a87806020384140c590f00442a1e01960021052b8c0ac0108291c7603010c54aa141800802a060f00c58075
  | 5, 0, 3 => 0x30e0026004a818d853100054c63b0180802a1e231ac026a50305c060109a81860021782540c690100412a1e1c004d060503050040110a8dc3c300100540c5310004cea060f00c2c15503150060133281828033280540c1e32004c0a630180802485
  | 5, 0, 4 => 0xa0c0040108281882080100541a3b0180802a060f004ea215030a43c4600a9d03c30010054aa1e181cc02a0306004121050307802133028786002009c940c02009c412a0638008020952f108061600a9bc106e1000543c031200420a060f1b404015
  | 5, 0, 5 => 0xf00cc2010828183c0c009a14c4020082420a5e0f00c027a50307806023ca8183c78010054bc1e0182802a062094c040750316804013ba8183c620100543c1c1e00420a47010044248503078ec0218a80c40010484140c1e3480426a060f00c04155
  | 5, 0, 6 => 0xf008028208287804014084143c030a84c20a060f06018015030a43c1d00a818a6020099d40c573495802a060f08002685030c100013fa8183c531c0054fc4601004faa060a00c0243503008027c04a9ec76120100540c1e3980442a062b95802605
  | 5, 0, 7 => 0x3050068a00a8183c020087d40c574480c02a0601928022e50300c580104aa2004014384140c1e4300426a060f00c028550307802133e28783a16009394aa02009a012a1e31004261050f0c1080200a9040401418414de083700802a06210c004015
  | 5, 0, 8 => 0x3078063800a9543c01099a140c143480802a47148ec2401503234060104a878d601109a94000d01808028551487860015238ec060121a8183c1200a3140c020388412a064594c4001503050040130297828300b0054fc030600420a3001004c0095
  | 5, 0, 9 => 0x3244060c00a87804014804140c1e1180802a062b8503a0152f13c3c3000a80802680484140c2a0100412a060f048025d503078600247a8187603010c543c300084cc0a06148780221503078600203a8188c640082540c3b0600442a060a00d1c015
  | 5, 0, 10 => 0x1487860010828788c0200a5540c940100526a7e01004427d50c00802090828183a0200a4940c460084c12a471d8080260503244062000a8183c180100540c1e1c004d0a060f0c04801503078062200a9783c1600a0940c1e010c442a1e0b004424e5
  | 5, 0, 11 => 0xf00c022508287806012904140c1e0100534a14018580210503264a60200a8183c121000540c301000412a064c0085e0950f00426680828183c2a0084d40c56008852ea960f0080260501808022e0828182802009f148e3b3480802a061803002095
  | 5, 0, 12 => 0x508788c0200a85c06160093940c140180540a9f0f0c004015030511a0300a85006020084140c1e180093ca1e010053a10503008022149291c2830010054c6571d80c02a062b850022154e00cac010828189e560088540c1d0084c12a064d80802935
  | 5, 0, 13 => 0x3050540200a87806013a84143c231800802a062094c02525378d8dc0203a8194a030082540c1e018800eaa401804264450305c3a0200a9780616008b940c1e0400802a06148780260503051460300a95460010982540c570f00c2aa065100802095
  | 5, 0, 14 => 0x3078022121a87806730084140c420180802a060f00c1401503020040133a8788c200084140c0356004fea1e5580802105032a8040154a81950532c005424020082420a1e2303002105030794e6400a8183c530101d43ca60100420a060f0c0c8015
  | 5, 0, 15 => 0x2f079600300a8186002008b940c170100442a065780cac01557078600109a98c3c30060054de08370080ea060f008025150300c028c04a818a00200825476300100474a1e0900426105180042609082818a6020399d40c1e5680426a471da3406015
  | 5, 1, 0 => 0x307860012929789e1e0180540c292b00442a060e1280209503078a00109a81806012e82540c1e018091ea060a0c02c0150f12802b30828183c6230805404013418012a060f00c040750f00802b2082819621e0180540c140e80426a062094c02755
  | 5, 1, 1 => 0xf00426683028a43c030084140c413295802a0312004121051d80c18010828183c58009a140c411000506a060f00c480150f118040108291c521e1800540c14180f002a06018085e44503104a67300a8183c300089548e3b1803002a1e230050a105
  | 5, 1, 2 => 0x5a0c0040104a8783a02008414c61e1800802a0631008020952380c040100281828010988543c200088420a06018082a0950f00c04310828183c3800a1d40c141800802a060084cc00950f030022108291c28030b00540c3d1800812a1e230e002105
  | 5, 1, 3 => 0x307806024f2aa0b4020084140c1e0185426a7b488c0040151d80c18011d291c60020092140006010040881e24808021050f0a82c012728183c3d1804d4065600a5c20a060f060480150307818014828183c30009d540c1e5b0f460a1e1800802b55
  | 5, 1, 4 => 0x300802ba04a8340602008e940c1e019ac2aa064a00802b95238ec021310a95c28030084149e032b00420a060f00c04b85032a0a60109a8183c03012dd40c1e3100426a471d8c00401503078607300a81882292980548ea51d80c02a5e0f1182c015
  | 5, 1, 5 => 0x199002090828183cc1010054bc1e6000442a5e5f8ec060153d9b0a60200a8197c1e4500543c031180802a062d8787a0250314c021333a80c04014904140c415e92802a063f00c180155e0c0040104a8183c2c008855761e01004c0a1e0180802005
  | 5, 1, 6 => 0x307806c500a819881e018055781e1800426a060f048b0015032fc280300a8180616008b943c380088420a06181600209503078a60129281806380082548e3b0180518a5e1d80c180155087870013029bc106e0084d40c8e00b0c12a060f0c002c25
  | 5, 1, 7 => 0x30ec600c00a8183c0300b2540c14018082aa060f00802c851d80c04011d281828031000540c1e1f06802ac70f0c0be0150f23460010828183c3800b19406020092074a0614804420950f0c0d6013528180656009e940c02009a012a060f030029d5
  | 5, 1, 8 => 0xf33804010828183ccd0105543c46320052aa060f004266852300802094aa8180602008b940c030600488a1e018048610503079980200a818521e1800548e3b01804baa060c0080209503078340159a8183c121200540c1e6580802a1e2300594105
  | 5, 1, 9 => 0x3078300109ab4880020084140c290a07402ad10a00c2c015030a5a00300a8183c03009494fc3001004faa060f33c04015030ec060217a8183c8e009f148e030600490a5e018580292503078600218a8183c1c1e80940c120600412a1e18058024e5
  | 5, 1, 10 => 0x31643c0300a8183c4a009f1476180100474a0601808020050f11802134aa91c76031000540c940084d26a06181580297503270065600a9bcdc1a0082540c572b004d0a03008244a10503078042f10a8788c4b0084140cd301804cca170180802105
  | 5, 1, 11 => 0x3079282c00a8787001300415ac1e0180426a062b8506001503078700161a8189e302b00543c690100420a060b8a8040150f0c004016aa8a406560084140c3d0180812a060180802d450307804014ea91c1a0301005548020088488a1e01004c0105
  | 5, 1, 12 => 0x30787a0309a8183ca60100540c290a00442a060f00c04da503050040134281810530100543cd92300802a066c00802095032943c0110a98cae1e1800540c1e5b0f406a0618008029250314c04013ba878e0020084140c420197c02ad70f00c02a05
  | 5, 1, 13 => 0xf008027c0828183c3f0088543c02009a16aa6c0f118040153187804013428183c46100054bc170185802a1e0680c040152393c065600a8500601098414c61e1816002a060f2ac040152380c040124298c523b0180540c120100412a060f11818015
  | 5, 1, 14 => 0x1d84804011d28183c1d0600543c030b0549ca5e0f1a42c01503078028c10a8183c120084d40cdc0100412a060f0a894015030c0360204a8183c03060c54bc1e0b004c0a1e1180802b550300c022e3fa850066b0084140c3b0180518a060a00c02db5
  | 5, 1, 15 => 0x300cb00104a878062c0084147c4a0082420a471480dba01503008028333a818ae122b00540c030400802a060f0740415503108060109a8183c0300b0940c1e0e88002a060f0c00243503008025104a91c523b0088548e3b01004d0a631d92404015
  | 5, 2, 0 => 0x2f13c060104a8182803009fd4aa1e1803002a1e4680c021050300c18012428182e300100540cd00180486a062800426095379b8440110a8183c4600a1540c1e0097442a6f37080020450300c040704a91c7618010054fc6201004faa412988002105
  | 5, 2, 1 => 0x30a4605600a8a406010484140c1e0181c26a060f11870015688ec060c00a9783c16009f140c410100408a062b80c440150300c480104a9543c30100054c63b0100442a4601004121050f11804016fa8183cde00b6d48e3b0903002a060f11804015
  | 5, 2, 2 => 0x238ec7a03012818521e009a14fc0301004faa062094c580150f11802130828183c3f0098140c1c1e00412a3b0180802e050180862090828183c020a88540c0d0180802a060a048040150315c06011728183c03010c540c8b3295802a1e1500802105
  | 5, 2, 3 => 0x3078247300a8183c18010c543c03010bc20a06010050409523848040124295c8c560084140c141800426a1e18080021050007804010fa01922033980540ce10195802a300100412b550f0c018010828ec0624008e943a020082420a631800802095
  | 5, 2, 4 => 0x30f9ca0104a8183c03720554001e118080280601808029250f00802e30828183c037100540c2c0088412a06588500601503078028510a9783c2a0b00540c140e92802ad12780cac01503078061a00a878600109ad540c570a00c02a1e0e80426105
  | 5, 2, 5 => 0x305c06020aa87944020084140c1e01a005ea1e3200442105238ec600109a818820109a0d4bc4f0a00c02a0601990020950322d7a4a00a81876302c00543c461800802a060f004268250180802443ea8183c4a008c943c300139802aa101004c0095
  | 5, 2, 6 => 0x5087802133028183c690600540c1e10004c0a290a00c02105528780601082b1c3cd92500540c880084d0ea060a23802215030a43c3d01a8183c0c009814bc412985802a060f0e00221503078602c00a9783a1600825428460100420a1e6c80802605
  | 5, 2, 7 => 0x2f078600c00a90480020084140c1e0180486a061d8481801503050940110a9797e1e1800540c410f0f404a060f11802ca523ac4760300a818843e2500540c295e80c02a0601005200953607804013028183c30010a140c9b01005d0a060f0c002e75
  | 5, 2, 8 => 0x2f058022104a8183c03013a543c0300a3020a060f048043150f14004010828183c0109a4148e3b0189002a572b0044210503004266804a819540200a1d40c1e6700802a0666008020950a0740401082818521e090054c6141800802a06148c002095
  | 5, 2, 9 => 0x3a0ec060200a8180601098b940c1e00a14c0a06010bc4209503078704a00a81806010489540c030094812a060f118960150305004014128182e030100540c292100c02a060a00cbe0151d80c02131d28183c032505540cd22000802a060f00dd4075
  | 5, 2, 10 => 0x300c44014ba8003c030500502e030084c20a060f0e0026050a00802210828183c30010bd40c032b005d8a060f008020450f190026008281804014e82543c1c2500420a000300c4401401004c009082818841d0100543c030097420a060f00dd6135
  | 5, 2, 11 => 0x307860ee00a8183c01650854521e2300420a060f004269d50300c027504a8183c53160054aa421800802a0662050060150f0042660082878e0640084143c3d1800820a7001004121050300c040176aa906002009114bc140e85802a1e01828024e5
  | 5, 2, 12 => 0x314c580133a81852141800540c14019ac02a062100802215638783a1600a8194a1e180054bc4f0f07402a06019cc020950307804013e2aa0a6020084140c1e0189062a550f008021f50f18804010828183c0200bbd43c030105420a0640004427f5
  | 5, 2, 13 => 0x32c4760300a9780c031782540c412983002a061d80cb00152f0502c0110a91c0601099214de08370b002a550f0c0b001529808026708281824010982540c1e1c004f8a060f0a8041550f118040178a819505a2c005548500100488a060f3c060015
  | 5, 2, 14 => 0x2f07806160aa91c523b1800543c30013cc02a060f00c04f250312802b304a8183c020388540c1e1800518a1e018050a10503221280200a8183c580088540c0200ac812a060f00c580152a878460200a818280300a5d48e3b0100520a000302004014
  | 5, 2, 15 => 0x307860017a2918c8010484143c302c00420a1e018e0021052380c024812a8183c3800aa540c1e1200442a1e470058610503118040104a8189e140180543c301c004c0a5e27878022152f07806c000a8788c02009a14066b00824d4a060f00c02e75
  | 5, 3, 0 => 0x32a03c3d01298c76300100540c03010c412a067a94c04015018580209272a90fc030100540c0c0088412a06019580243514878022108291c76030089543c02009a020a060f0059460503078540200a98c9e1e0180540c290180412a060f0c0025d5
  | 5, 3, 1 => 0xf0a80213082bdc60020082540c1e1808002a1e09030021050f0f8c8010829780c1e1806d5280200a4c20a060f0c018015238ec04014ea8183a020082548c010982420a060f00802f650f0600401082850064a0084140c1e2300426a061000442095
  | 5, 3, 2 => 0x3108064a00a80c042f04841400060f0680283b01808020053f00c02133ea878600200b8140c29018045ca3b01808623a5033e4040104a80c04012400140c1e018c426a060f3e0940150315c8c5600a8183c300105540c490100412a291d80c023a5
  | 5, 3, 3 => 0x30508c0200a91860020082540c1e3200442a060f00ddc015031f8060218a819505a0084d40c1d010045ca471d80ce60150f0f406020829bcdc010981148e911800802a067d850060155200c04012229783c16009a1482530084c20a060f00df4315
  | 5, 3, 4 => 0x1a00027f0828191a300082543c120100420a1e0180594105180080209082818060109a4940c290a00c02a062ba2460015030e0022104a8185203009fd40c140e85802a060f25004075238ec240109aa8804010484140c03400bc12a1e230c0c8015
  | 5, 3, 5 => 0x1e230c002135033d5f80200a85006160093943ca73200420a552b8c0ac015318ec060c00a91c763e2500543c303200420a473614c04015
  | 6, 0, 0 => 0x18281d0100540c5701a00020960316c3c53010058ae1e01804261060307806240100580c1e1800426db603079fc030100580c410f00802606688182803010059fa1e01808021060300c02131082580cbe148780601603078600200a5d80c1e1f36494016238183c1d0100580c9c0f00c04016
  | 6, 0, 1 => 0x183c500100540c1e1d80c400160300c040c008258bc1e18008021060007860010984140c3001004d009614878060200841800062b958022150f118a6020084180c141f00c0401603078060200ad5968060180802096032fc06020082580c1e38008021060307876030600583c460100412106
  | 6, 0, 2 => 0x300ca002008258f6064880c04016239543c300100580c1e8080c021360300c04200082580047148ec060152381806020092180d000f00c040160f00c0401418418de1e019b9d40762f01806010982580c1e7f80802216030c00401049fd80c4f0f0c00401603078066b2b00580c1e01804265d6
  | 6, 0, 3 => 0x20878a6020084183c3e0192802106030786001099a18001e01004d06050f0080221081a99a2471d80c040160315c06302b0058821e01880021062a878060200841a041e01808021060300c0401049a98fc1e01808027d6031f806022b0058de6e010bc420963780cdc012902580c410f25004016
  | 6, 0, 4 => 0x37878dc020081180c1e01c10040165e01806020082580d030f00c040162393c3c0301005800060f07094015520183c030100588e3b01809ba0163d8183c12010058006f019b844015030c00401049118000601004c009537878066e7584d800060f00c025d5030c0040104a4d80c1e0195802976
  | 6, 0, 5 => 0x18c7603010054bc060b80c040160307a10020088580c1e0180803076032a03c5a0100580c1e8300c040160307838530100580c1e8280c040160316c3c030100583c020b004421060001828020088540c0200885860961d80c0401081f5948030100412106238ec7c030100583c300112802106
  | 6, 0, 6 => 0x315c3c140180588e1e1d848040160313c3c032b00580c1e0180a180163f0788c020084180c1e1f00802836858183c030100580c1e1c004426060f0080221081f580c1e018080248603078050a0088583c4601808021060300c0401049f58de0337088029760f00c04e60084180c1e8480c04016
  | 6, 0, 7 => 0x307838030b00580c1e4a008022165e0183c030084d8de0337004ea096238180601098258de1e299b8580160315d7a030100580c0301004130e62f0183c0200981800060f0042660503078600200b0d8aaa80f0c004016000183c3d1800940c1e01808030d623878600200841806020092012106
  | 6, 0, 8 => 0x5081804011082598e060f00cbe0162a81882530100580c410f00c58016030787cbd2500580c1e018082a4e62f0183c690100580c1e0180802926000183c030105540c14018c004016032a076030100580c1e019ac026a60f00cca020084180c3b18008ac0161d80c0401048418de6e40004427f6
  | 6, 0, 9 => 0x30787c4a00acd80c0329808020960311804010484180c570f048040160001950530100540ca80f008022162f0183c034700580c8b0f0f8940160f008022104841800b40f0c0040150315c60020082580c1e0100540216030780601099f580c1e4700802606000183c620100540c030115802446
  | 6, 0, 10 => 0x2f018ae1e0e80580c1e01004427c603079b202008858de53370b0026760f00c600200ad580c290f0ec022160f11880020084180c1e1d80802686033ec3c300100583c030e808021063187806300100580c1e23190021060011c7602008854aa5e0f00c2c0160f14c04011084180c1e5180802216
  | 6, 0, 11 => 0x307900020088583c032d00802106030a43c036e80580c1e01808031060f00c02133304180c1e0112802606030780616009398000629808026750307804011099d88e3b01808ac0160307838030100580c9401804260960f0ec06010984180c1e2980426db6030787c460100580c1e8780c04016
  | 6, 0, 12 => 0x1bc106e0100540c1e230042610603078060200c4d80c0200a0c420960315c3c300084d98e060180802096030a43c3e01805a24060f00c04016031b03c02008859501e18008021060315c3c1c18005806020084c12106508183c010988580cd20f00c0401688878066e0084d8bc060a00c02136
  | 6, 0, 13 => 0x300c04016d82580c8b0f19404016238183c02009819a2060f0740401637878066e1600583c0301004203a62f0183c02009f180c290f0c00401603078066b0100580c1e01808031560307806013336d80c1e1f19404016238ec06300100580c7e01808027d60300e28020082580c030084d40096
  | 6, 0, 14 => 0x2f07806160084180c1e1f074040160307806020093980c1e0180802b96238183c690100580c57019580209603078060200c598de6e2500566096030780401099a18de1e370080e216030783802009a18aa060100442096019ac0401048418de884a1b804016002f03c300100540c412980802106
  | 6, 0, 15 => 0x3078060200a5d800060f00c70015031043c30100058fc1e0100442106238ec06020600580c1e01808025260314c040104a4d80c7e018080209603078060200b55800060f23802c350345c06020082580c1e0100442a960007806640084158e060f00c021360300d00010982580c570194cac016
  | 6, 1, 0 => 0x34643c02008858aa060f004262160f00cd6010984188e1e0183002106239783c30010058bc572787806016030796003010058bc1e018742c016030787c5a0100588e061d84804016000183c302c0054bc062b878022162f1043c030b00580c1e01808031860305c3c030100580ce10f00c04016
  | 6, 1, 1 => 0x379b840011082583c030084c204e603078600200c6d83c02009a04210631818ae1e018058bc1e01808021062a8787c300100580c0301004d0096520186002008258aa1e488c00401603078763d018098ae1e2300802106030788c022b00580c1e8d00c0401600018521e00885400060f00802685
  | 6, 1, 2 => 0x2f0183ca3018059a24f0f00c04016031503c0301005800060f06004015030ed7a030100583c030147402106030794e460100580c020088412106034703c03010059a2060f008022160001828032500540c7e0f00c02136030788c30010058bc060f00c02a060313c3c030100580c290f00cac016
  | 6, 1, 3 => 0x2f0183c2a0100580c3b18008020960015c065600841400060f048180150310404011082580c1e1f00802216030797a020088580c290f00c60016238ec06020b0058001e23008029550f00d1c020084180c1e01808031e60305006530100580c1e488080221600019280200a4d40c140180802096
  | 6, 1, 4 => 0x1806021782540c1e448c004016001bc3c6e0d00558e060a00c04016031043c300100580c1e0a00c021362f07806160088580c1e0084c4210652018a002008258005e01858020953d81806020082580c1e0100442b360322c3c020088580c1e018042668623a9006020082580c1e1d84804016
  | 6, 1, 5 => 0x300c04560092188e1e0180802106030788c02009a980c1e18004266665e07876030100588e3b0180802096030f806010982580c1e1d8c0021360307928020099d8bc062094c040160001882530084d40c410f0042621603078071f010058bc060e808020960f0f8600200841806020082420956
  | 6, 1, 6 => 0x3078060200a7580c880f008026065a0183c1d0100580c1e09008021360f00c04013004180c1401808022e6030780401302a580c3001004260960307806010991180c1e01804269363d8183c030084d80c1c1800802096000183c3d0180948e3b0194c040162a87860022b00580c030148002096
  | 6, 1, 7 => 0x2f0183c1d0084d8000651008020950307806652b00583c0391008021063780cdc801782583c030084c209562a8183c030600580c1e18008023a60315c3c030099980c1e230082c0160f00c04f30084183d08018080210603078060200c858aa1e6c80c040160005006020084140c1e01a0094016
  | 6, 1, 8 => 0x5d8183c030100580c410f14c40016030787c4a0082580c1e0e0c0021362f0183c300b00583c7001808021062a9b03c030100580c290f00c2c0162387876030084d8aa060f00c40016030788c02009f58ae1e0100442106920183c030100580c57018080209603078060109c8d8de1e4a1b804076
  | 6, 1, 9 => 0x6b8183c030100580c570f070060160f0c00456008419a2060f1a4040160307980020088583c03010054010603078060200c9580cbf1d80c040160f0ec8c02008418bc0601004420960300c240200825800060084c420952f0183c301e0058000601a00027f5000183c120100543c940180802106
  | 6, 1, 10 => 0xf36406020084180c1e2314c0401603078062c0099d83c4601190021061487876030084180c1401bf0040160307a4e020088580c1e0180803266030ec06020600580c1e23008020960001884030100543ca30180802106030787c020098188e062094c04016238183c30060059501e0180802106
  | 6, 1, 11 => 0x30a43c030082580c1e6f00c0401603078060200bb180d280f00c040162f01852140180580c030100412b5603078060c0084198e060f0f8940162f0183c300100588e5e0f00c2c016000183c300d8094c6060180802096030a43c0301005968060f00802216032fc3c020088580c8e0100442096
  | 6, 1, 12 => 0x307804200088580c1e01880021060f00d0002008418005e0a00c2c0152f0183c01098858000628008020950307806120084d8de1e269b804076030a43c032980580c03180042609603078060200ca583c0301004ce1060300c0401221fd9ee060f00c040160f0080221082d580c1e0103002216
  | 6, 1, 13 => 0x34083c0301005800062b8c0ac01503078060200ca98aa1e180082c01603078c4020084180c570f00c024e637878066e1601d83c46010042610637950a66e0084d80c0225004420960310528020082580c1e1f2500401603078068e00acd8de1e37004a4216031043c03060058d81e0180802106
  | 6, 1, 14 => 0xf118d602008418de0337008b8096000183c030101d4aa03010041210603078060109ad580c0301004907d6968183c030100580c1e5e80c94016030783a02008258001e1f128021052f018281d0100580c1e01004426a60307a580301005a56060f00c04016690788c020084180c1e4700426216
  | 6, 1, 15 => 0x30780602730059101e01808021060300c045f0082580c1e01808031b6030080221300258005e2787806015031054653010058fc1e1d80c04016030ec0602009f59480601808020963794cdc200099d978060f00802216238180401108258de54019b80266603078064a00acd83c3e2980802106
  | 6, 2, 0 => 0x2300c04010484188e061d80c02136031f83c46010058f6471d80c040163d8183c03398058bc570f00c02106030780401109f583c3001004206a60341806020082580c1e2300c04016000183c03120054aa060f008026860316c06020082580c1e0115802606000788c020084140c1e01830023a6
  | 6, 2, 1 => 0x18060c0082540c413614c0401603078600200981800290f00c021050300c050c008258de6e01004e20960f11806640084180d2f0f00c040162a8786002008258aa1e0180426106638183c1d0100588e060f0c0040160300c04012402580c570a00c04016034b83c030100580c412980802676
  | 6, 2, 2 => 0xf0ec04011084180cf50f00c0401603078060c00885948060f00c021365207806020091180c1e9800c040160f0c004160084180c3b0180802096000182830010054de41041b8040160f0080221438418de1e37004ea21603078068e2b00588e060f004262162387824020084180c03010050e096
  | 6, 2, 3 => 0x307807310100583c30010f0021060307806200088583c3001004207d60316c3c030084d8bc060a008022160300c040104a499a21e0180802106000183c1c1e00543c030100420df60001806200082540c1e0084c426060325004011082580c0301004cc0960307a10300100580c1e01004d11b6
  | 6, 2, 4 => 0x2080c04010484183cbd01808021060307870020088598e550f0c0040162f079b2030100580c1e4480c04016030788c40010058001e1800802b552f0197e1e0180580c1e01804264860f00c04012411183c910180802106000783a020084143c4601804261060018c3c30010054de41299b804076
  | 6, 2, 5 => 0x30a43c140180588e571d80c040160343c0602008258de5337008026760f00c04015984188a060180802096034cc3c30010059161e01808021060307804013404183c3b0180802446238183c0300a318c6060a00c040162080ca6020084180c1e0180426876034c83c030100580c1e4a0c004016
  | 6, 2, 6 => 0x9a0183c0301005800062080802835638183c020088583c302980802106031043c02009a180c1e518c0040160320004011082583c020084c421062f018064a00825800060f008028250f0c00401048418bc060f00c041560300802210499d80c1e1800802a060307006020082580c1e468c004016
  | 6, 2, 7 => 0x19100200a1d43c4601004209560300cd6020082580c1e014d802216238ec06120100580c571d80cac0160307936300100580c1e01808024362087806010984180c1e01808023a60300ca6010982580c1e6c8c004016030a43c3b1800580c1e0084d402160307a6a0301005800471d8c004015
  | 6, 2, 8 => 0x307838030084d80c6c0f0c0040160315c3c5600885800a10f00802605379b80407108258de8b299b8400160307804160098180c1e18200040160307806012409583c6b010044210603078281d0100580c1e1800802676238183c030097580d370f00c040163780cdc2c008258060200824203a6
  | 6, 2, 9 => 0x3078066b0084d80c0301004129762a81860020082580c8b2094c04016032200401108258005e0f0742c0150180802210484188e290f0ec06016031f83c020088583c46018c0040160307a2e020088580c411f14c04016030787603008959a25e0f00c2c0160300c04010493980c030100412b96
  | 6, 2, 10 => 0x239b03c0301005800060f0080290503078060200ce980c1e0c008023a6238183c031000580c1e5180cac0160346806020082580c3b01808027f6000180401340255480601808024460315c3c460100580c1e01808033960300c02136d82580c1e018e0022169c0183c03010058aa060f04804016
  | 6, 2, 11 => 0x3078a602009818bc062b87860016030780401109fd80c1e0180a3a016000ec0602008e94bc0301004121062a81884030100580c5714878060163f078600200841800030084c1210537878066e1100580c1e01004c00960f29c06020084180c1e01804264e60305076030100583c031800802106
  | 6, 2, 12 => 0x5f8780602008418000601808022e503078066b009398c61e1d80c040160307a10530100580006148786001537a50dc0200a4d80c1e01804269762a8183c300084d80c1e1c00802606030782802008858f6550f0c0040160307806010994980c880f004262160313c06020082583c030084c42106
  | 6, 2, 13 => 0x307806ff0100580c415e80c040160315c3c1d0100583c03010300210603078060200cf180d3b0f0c0040160f1880401081f58de98370085e0960f0c004013404180c3e01004420962396c76030100580c414880c040162f0183c02009a1800060f00426685379b8ac0110a5d9681e0180802106
  | 6, 2, 14 => 0x3079223001005800060f00c025250313c3c030084d80c5701958029760f00c04200084180c4129808ac0160001828030b00540c1e01004424462f07806010984188e3b0180802486030782402008418005e0f05802215030788c0200ad58f6060f00802216030c00401048419a2060f0c004016
  | 6, 2, 15 => 0x32a03c530100580c8b0f0c0040162f078066b008418bc060f00c02db6031043c120100583c0200884209560310460020082580caa0f00802216030787c300100580c1e5e8c0040160300c040104a5580c540f00c021360180894010484180c1e01808033d62f018280325005800471d80c18015
  | 6, 3, 0 => 0x5e07806020084180c1e0084c42b36000183c0200a7548e0301004121062a8788c020084180c572780cac0162f07806300b00580c1e6c94c04016030786001098418001e01004c01052a95c3c3001005a7c060f00c040162387876020088580c1e1f0042621603078600200acd83c034200802106
  | 6, 3, 1 => 0x638183c032500580c1e01c880401603078060109a5580c034012802096031b03c031000588e06148ec060160307806027980580c1401808024e603078a6020099d83c0200885861060001828030100540c030084c124460300c04016182580c030084c12936030c0b4020082580c1e0188002676
  | 6, 3, 2 => 0x3008ac0110825a82060f00c0401600078e0020084140d400f00c04016032f83c030100588e060f00802686238ec06020084d8de1e041b804016318183c490100580c1e09008023a60f00c053f0084180c1e1d8f8940160307806380098180c6c0f14c04016031043c300084d8dea23700802096
  | 6, 3, 3 => 0x1824020082540c1e01a002c0164a00c0401048418de1e299b8040760316c521e0180580c1e018080342603078605a0084d80cfb0180802096238780601098418de41299b802526030792803010058de1e019b84007603104a6021000580c1e018b00401603078040134181a48060180802096
  | 6, 3, 4 => 0x318187603010058ae1e180080210637820dc020099d80ca80f00c04016031043c030101d9421e01004421062f05006020084180c290f00c02486508180602008258aa1e1800802b56030791a030100588e060f060040160011c06020092140c1e1d91804016030c004011082580d330f00c04016
  | 6, 3, 5 => 0x3078040110ad580c2901808020963794cdc020399d8c6060f008022160307936030100580c41298082c016030780602009f180c1e01d0c0401603079b2030100588e060f048180165e01882530100580c570180426096030788c023200583c6201808021060307946030100580c300100412e86
  | 6, 3, 6 => 0x31b03c030100580c410f00802876032a03c02009a1942060f00c021367b81806020082580c1e01a0004016030786001098858bc060f04804016239f8060200841800060f04802135688183c03060058bc061800802096032a03c302c00580c1e0180802676000186001098254821e2300802106
  | 6, 3, 7 => 0x37904a66e009d580c3e4a008020965a0183c300100580cbf0f0c0040166b8183c030084d80c1e0a00c940160307806ac0100583c030084d40106030788c020084d80c1e018080344603078761d0100598e1e018080210601a0004010484180c5b0f16804016032a83c020098180c030100506096
  | 6, 3, 8 => 0xf00c0401083c580c1e4a008029360300c0547008258de1e019b8040765201876030100580c4101880020960f00c04016d84180c1e1800818016035183c030100580c1ea280c040162381876020088580c0301394020962a87860022f80580c1e0180802e062f01884030100580cd20f11804016
  | 6, 3, 9 => 0x78066b009a940c1e1800802326030780624008e98ae1e01958021060307860021000580c1e6f00c0213603104a6020082580c1e1f14c04016030788c6b0100580c8b0f00c40016000183c4a00acd4bc060f0c0021360310406531000580c3e01928020962a87804011084180c290f00c02136
  | 6, 3, 10 => 0x2a87876300100580c1e0117c02216030082c0110825800060f118040152f07806160082583d17018080210603078a60200acd80c1e180080349603078060200aa580c30011280209603078060109a0d88e064880c040160322c3c530100580c1e0180427486520183c020088592c060f00802216
  | 6, 3, 11 => 0x307806021782580c1e2300cc80162f0183c1d2500583c460100442106000788c64008414de41329b8ac0160311806020082580c1e0e07404016000187603060054004601004121052f07806530b00580c5b0f00802216030786002009a98de4137080028360315c3c02009818fc1e0180802106
  | 6, 3, 12 => 0x183c03010c540c1e01004cc2160007806160093940c88018080267603078385a0100583c0301004d010603078540301005800060f03002215031043c530084d978060f0c0040162381860020082583c0301004214a60334c3c030100580c570f1a40401600018521e0180540c1e0100442486
  | 6, 3, 13 => 0xf0500602008418bc1e2300802106000788c010984143c0320008021062a818ae032b00580c1e01990021060f00c04013f84198e5e0f00c2c016030786002009f59a2060f00c04016000183c200088540c1e01d2c0401603078060200b7d9480601804260965200c04010491180c033280802096
  | 6, 3, 14 => 0x2087804011084180c030e80802096238183c300084d80c1e51008020960314c04011082580c410180802096030797a03010058bc060f23802216030783a02009398aa1e1800802136570183c03010058aa1e0e0c004016030792203010058007e01808027d5000183c1d0100540c1e2300c02136
  | 6, 3, 15 => 0x307806650084d80c3b01804260961d80c04010491180c290a00c04016030a49e1e018058006f370080204550878060200ad580c1e0180802b36000183c490100540c9418008020960322c3c030100587c0301004121060f0ec60020084180c1e018c01801600018065600a5d400412980802105
  | 6, 4, 0 => 0x32a06002008258bc060f12802216238780602009f580c032d00802096030780680009fd80c1e470080287600019505a0100540c1e0e008022160300c02133302583c0301004881060f00c0401498418f61e0180802106030780630100058ae1e01804206a62f01828300100580c990f00c04016
  | 6, 4, 1 => 0x300c0401048e98de6e0100574096030788c0200a5580c1e01874021360f118044a008418de943700802b962f0783a0200841800062b8500601503078a60109885800471d84804015000189e032b0054de1e019b804b860307876030090d80c1e1f008026860307802131082580ca80f04804016
  | 6, 4, 2 => 0x638183c300100580c3040008020960f0c00401098418de53370042667600018060200a4943c1c1800802106379057a6e2500580c5701958021062a81828030100580c5701994ac01637878dc2c0088580c9b18008020960307884030100580c1e35808022160f0f80601098418aa031800802096
  | 6, 4, 3 => 0xf1180401300418de6e47005860962f07828030b00580c1e2800802096238a476030100580c412b80cac0160000802210484148e060f00c480162f0183c0200a0980ca80f0c002136000788c300100548e1e23008021060307804011093980c1e1800426a062f01806160082580c1e0196802136
  | 6, 4, 4 => 0x31043c030094980c1e0084db62160315c3c302b00580c1e1d8080260623818060c00825806022b004121060307a8a120100580c1e01004c08763d81882530100580c030100412e8603078040110a5d800060f0e0022152a87806300084d80c1e01804263a60f0c0d602008418de1e299b802526
  | 6, 4, 5 => 0x780213108414e8060f00c04016239547603010058aa060f00ce6016018c004010484180c7e0f0c004016032a03c032c0058de1e1f1b83401603078074c0100580c1e01808027260307a2e300100580c1e01808025d6030794e0301005800060f23460015030a476032b0058001e1800802105
  | 6, 4, 6 => 0x300c021304a5d800060f00c024350307a4e030100580c570f00d000160f00c054d0084180c0200884127f64e0780602008418de1e3706802b360313c3c020088580c1e01158026860307806c00100580c1401808021060307a02030100580cf50a00c040162f07804011084183c030900802106
  | 6, 4, 7 => 0xf00cd6560084180c1e01830020960f00c60010984180c1e18008027f60315c06560088580c1e01804273a60307804010998183c030100420b5603078c402009f580c1e018080e6763187806020084180c1401874040160f23804011084180c410a00c04016031f80602008e980c034700802096
  | 6, 4, 8 => 0x31043c03009d580c1701808024e637878dc021788583c02250044210603078062000825800060b80c040150322d7a03010058aa060f0f894016030080221049118de1e019b8025260307806530600580c020088412936030780602008c99a2060f048040160307828300100580c412b94c04016
  | 6, 4, 9 => 0x63879b2030100580c1e1800802446000183c02009814005e0f0c02c0153d8183c30010058bc0601808022e6018080209081a98fc0301158021060307806840100588e3b0180802106030787c120100580c3e18008020962f0183c033580580c1e01a380213637a50dc0109a4d80c1e0194c40016
  | 6, 4, 10 => 0xf0c004010825580c421f00c04016000183c69010054bc060a00c2c0160f00802213004180c1e01004d14960300c0401300259481e01808021062390476030100580c410f00ce60160001852032b00548e1e01004421069f018060200825978060f00c04016238180602008258aa060f11804016
  | 6, 4, 11 => 0x2387876300100580c410f00802836030787c300084d80c1e01808034e62f0183c0300a5d8de1e4a1b85801603078040110c8580c1401808022162d878060200841800060f0e0026050342006020082580c3b01158022162a818521e0180583c030117c0210603078040110a75806020b00412106
  | 6, 4, 12 => 0xf0ec06020084180cfb0f00802216032203c0200a1d80c1e010580268637820a66e0100583c03010050e10600078060c0084148e060f0080290603078060200c3980c9101808ac016030787c4a0084180c5701004420960f00c04012404188e3b0196804016018080209081f580c1e01004c0c66
  | 6, 4, 13 => 0x3078064a0093980c0340058020962f0189e1e0180583c0335804206a6031043c3e25005800060a00c021350007806200084140c940194c04016238ec0602008e98aa060f07404016032bc3c030100583c0301004cc1065d8183c020088580c1e1da34060160307806010998180c940180802096
  | 6, 4, 14 => 0x30780638010059481e01808023a603078c4030100580c1e09008ac0160307a2e530100583c030084c207d6030786002009dd80c1e18004274f6032a00602008258001e3100802105030c004560082580c030100540096030788c020084183c030119002106030780601501998bc0601804127f6
  | 6, 4, 15 => 0xf0f88c020084188e063f00c040160307928030084d80c9b0180802096030a43c020088580c410f11804016030a43c030084188e3b01808022160336406020082580c291d80c020960307860022c00580c570f004262160194c04010484188e062b80cac0160328c060200825800060f008027c5
  | 6, 5, 0 => 0x1543c02009a140c1e01c50040160f00c0213048419a41e0180802106031b006020082580c1e1f008028762f078064a0084180c411487806016638183c030100580d2f0f074040160300ca6020099d80c0340008020960f07006020084180c1e01004d009603078060200d4180c030100412676
  | 6, 5, 1 => 0x3079b2030084d80c1e1800802b563f00c0401081f58de03041b804016030783a020084188e5e1d80c040160310476530100580c0356008020960011c76030084d4c6060f0c0040160f00ca6010984180c1e5180c021360307aa2030100583c3b01808023a6031043c650100580ca80f00c02136
  | 6, 5, 2 => 0x30780602008b980c1e0900818016238183c0200a7580c9401004129363780cdc02038258001e1800802605030a43c032d0058f6060f00c180160001882531000540c410f08002216000183c03160054aa060f00802216000187c4a008254de6e01005066760f00cd6020084180c1e0180802f16
  | 6, 5, 3 => 0x37879bc6e00b6d80c7e0f00c040165201804011082580c6c0f00c021360f00c0401081398f66c0f00c04016000183c8d0180540c1e01a00021360f00c0401084598f6060f00c40016030f8a6020082588e060a00c04016031043c1d0100580c1e01804266760307804013030d8bc1e1d80c2c016
  | 6, 5, 4 => 0x2a8786002008418bc062b80c02096030788c020088593e060f00c04016000183c463200548e1e1d80c18016031043c5a010058de4137008020463795c066e110058fc0301004121064407804011084188e061d8c004016000188c020082540c880180802096030a43c030090d80c1e0a00c2c016
  | 6, 5, 5 => 0x3078060200d498001e01004d0105000183c2a01005548060f0c004016000185203008254bc067d87806016034b83c02008858de1e019b80e13603104a6020084d88e3b01808940160f00c02136d8418aa060180426096030780602188e980c1e018c0b00162381806020091183c03010052e106
  | 6, 5, 6 => 0x316c3c300100580c3b01004420960307824020b00580c1e47158022160307860022f80580c300105802096508183c020098180c02008850e0962a9043c3001005978060f048040160307854020093988e060900802096030787c530084d80c290f00c0221637a2cca6e2b00583c460115802106
  | 6, 5, 7 => 0x307860020092188e060f00ce6016030c0043c008258fc1e01804261060180802093f84183c461800802106030782803010058bc060f1180401637904a66e1600589e1e0180802106000183c460084d40c1e01900040166881806020082580c03a580802096032203c030084d80c1e828c004016
  | 6, 5, 8 => 0x334c3c030084d8bc061487806016032f406020082580ca50f0ec0601603250060200a4d80c410f0080221603078600200a1d800060f0c01801503244060200825800060e80802095030a43c034500580c1e01a00029760307a62020088580c1e0c00c040162f0183c1d0b00583ca72300802106
  | 6, 5, 9 => 0x30787601098859781e018082c0160300c0401598258f6060f00c04016032a076300100580c8b018080209603078061206005800060f0c04001503078021310a1d80c1e0e0c02c016238183c120084d80c1e180080266623a903c030100583c3e0100442106030a4283b0180583c460180802956
  | 6, 5, 10 => 0x2087860020084188e1e0180802486030c0a6020082580caa0f00c040160300802131082580c0340004127f6030ec0602008e980c1e09008020960300c021304841806020082488106688183c030084d806020082526106030780213330858bc1e01858024e6520183c500100580c1e0180803536
  | 6, 5, 11 => 0x310406530084d83c038f80802106030780401108e980c410180426096030780602009e980c1e5e80c0213637878066e0d005800551800802095570183c030084d80c1e0180803236030788c02250058aa060f008026060307922030084d80c1eaa00c04016238183c3e25005800060f07402135
  | 6, 5, 12 => 0x307860530084d8de8b5e9b894016238183c46010058bc060f058022160307860010982583c0301005861060f0c0b402008418bc060f0c094016378f8dce5008259a2062b80cac0160f1180401081a980c1e0180426b36030a43c03250058de6e16004420960322c3c030084d800a40180802445
  | 6, 5, 13 => 0x30780602009dd80c1e01804274f62f018ae140180580ca201808020960322cae032b00588e0614878060162a9783c300100583c46010580210603078606b0100580d550f00c04016001543c300084d48e061d80c1801637878066e400bd876030115802106030788c02009818de413700426836
  | 6, 5, 14 => 0x782402008414bc060180802926000c004010484140c1e01004c01062f0183c033280588e060f00c04316030786002009399f61e01808021060001852140180558e062100c040160f1180401081f588e060f030022160f00eac020084183c022b004421062b80c0401048418de883700426876
  | 6, 5, 15 => 0x315c3c02009a18bc4f0f00c040165087806020084180c03a6008020960f0c004011084180c1e7c00c04016
  | 7, 0, 0 => 0x183c031800426c6f2b80cdc5600885d8e5503078060200b8000c1e0180802b560315c9e1e0180802e6f0f00cdc020399dc006303078060200b0000c1e4700802216031043c030105802e6f019b91c0200825cde033700426094bb8183c0301004207d7238183c3e0180802e060f0ec060200921cde570f00cdc8000b9bcdc0200884127f7
  | 7, 0, 1 => 0x31043c032980802e00238183c020088580c410f00c040104b800aa1e01808021060011c0c3b0180802c060f00ca60200841cde1e019b91c0109b9bc3c03299b840017379043c0337004eae060f00c040104841c00060f008940110b1bc3c03370800209737a2d7a033700802e6f37008022104a4dcde412b94cdc0200b9780c1e018c004017
  | 7, 0, 2 => 0x238183c031800802e0003078060200a1d8000003078060c00a9bcae6e0100442097000183c030100490c000f1180602008418de410f1b8040141b91c0c1e01808ac01737878dc020088642e060f00c041600885c0c1e1f364060200b8000c5b0f00c040160001806020b00412c0003078040110981800a403078060200b0183c3b0180802137
  | 7, 0, 3 => 0x238183c030103002e7b2a8183c0301005c00410f00c04010831bcae1e37004262170001806530100412c060f00c040110825cdea3019b8040104b9bc3d17299b804017031f83c030100420e6f208787c6e25005cde940194cdc0200b80000060f00c40015000183c0301004ccc6f4a00cdc0200825cdefb0f1b8040110b9bd101e3700802877
  | 7, 0, 4 => 0x1bc7c6e2500412c0003078066b010058bc060f00ca60200b8000c1e0194c021363787946033700426e0654078063001005cde410f194dc0200b9780c1e0180802097000183c030084c12c6f0f0f8dc0200a1dc005e03078064a00b1bc065337008026773780cdc800100412e00030783803010058de0337008020933b9bc3c94019b802137
  | 7, 0, 5 => 0x19101e0100442c000f00c0401108418de88019b8040104bb1cbc060f00c04017030787cbd0180802e000000c0401048414aa062b878060200b8000c1e01808024e637878066e4000426e6f1f14cdc0200825c8e060f00c041600b9bc3c03370042667737a50dc020082526e0037904a66e100058de410f1b8400110b800de1e019b858016
  | 7, 0, 6 => 0x238183c030100412e002f078060200841800000f00c02130829bc3c6e4715802217379b8040110a1c12e6f0f0f8a66e0084dcde1e019b80401a9380000060f0080268537904a66e0100426e0003078060109b6d80c1e1f00c040159b9ec0c410f00c040170307806022500412e0003078060200a5d80c8b0f0f8060200b800aa060f0c004016
  | 7, 0, 7 => 0x37a2c066e0100412e6f0f1b8021310a1dc00060f0f8040110b1bd7a03370080209737a50066e0100526e062b878060200841cde410f1b8040110b818ae1e01994040172a8183c03010056ae6f0f00cdc8000a5dcde1e374c4040110b8000c0301004127f6238183c032980802e000313c3c03010058de033752c040104b9bd101e019b802137
  | 7, 0, 8 => 0x378797a033700426e6f0f550066e01005cbc060f050060200b8000c410f0c004016000183c03010052ac000f00c044a008418de6e01004262104b9bc066e40004127f70307928030100412e000300c0401049118000601808020949b1bc3c6e0084ccc21703104ae1e0180802e6f0f00cdc0200d4dc00060f0c004010831bc066e0100566097
  | 7, 0, 9 => 0x18ae030100412c5503078760301005cdea2019b8040104b9bd1657019b8ac0170307806800100412e00030ec06022b005800060f0c0b40200b0183ca30194c040170011c3c030100420c6f0f00cdc0109acdcaa060f00c045f00b9bd161e019b8021373790406533700426e0614878760301005c0c1e1f00c600200b9bc82033700426097
  | 7, 0, 10 => 0x3d91c0c1e0180802e00030a43c03010058006f2b9b8ac0110b1540c1e01808021373795c066e4000412e5e0315c3c0301005c00062b878060109b0183c0318008ac0173780cdc010988412e00508183c0301005800060f0c0040110b00000060f04804015000000c300100412a00033ec3c030100580c570f00c040110b8000c1e0115802216
  | 7, 0, 11 => 0x30787c032980802e000307860022500580c1e1d80cb40200b8183c3e018080209737878066e2b0052ee00031043c5301005800060f0f8064a00b0000c410f00c40016031043c3b0180802e6f20879286e01005cde0337008400104b8000c1e018080283637878dcff0100442e060f0ec060200841c005e03078600200b00000060f0c002135
  | 7, 0, 12 => 0x3795d7a033700802e6f0f00cdc0200c35c0c1e019ac04010838008e060f0c004016031043c030100426e6f0f00cdc0286005cde1e1f1b8040141b9bc3c6e0142802217000183c460180802c00000788c020084148e062b878060200b9bc3d06019b8040170307806020084c20e00030780416008858de6e0100442c304b80148060180802096
  | 7, 0, 13 => 0x183c530100442c6f0f28cdc0200885cde1e1f1b8940159b9bc0653370080209737a2c3c3e3712802e00030780401108258de410f00cdc2c00b9bc3c3e5e9b8940170307876030100442e060f00c60020b005c0c1e01808022143b8000c1e01994040160001876030100412c4703078061201005cde1e4a1b8040110bb1c0c1e1f00c04017
  | 7, 0, 14 => 0x307806300100412e00032a03c30010058000601808021304b1bc3c6e4000802217000183c032d00802c00030780601099998006f299b8040133b1bc3c6e01004426770307806530115802e6f4a00cdc0109825cbc060f0ec060200b8000c1e1d80c0213637878a66e0084db6e060f00c045600825c001e1f00c04010830000c1e0187404016
  | 7, 0, 15 => 0x37c5c066e0100412e00000780401108414de0337200021304b8183c3b01808940173795c06533715802e002f0183c030b0058de1e019b804015cb9bcae0337158020973780cdc0200b6c12e6f45878ca6e01005c00550f00c600200b0000c1e01808023a637878066e00999b6e6f0f0f8ca6e01005c0c1e01808021310b9bcdc0200a0c42097
  | 7, 1, 0 => 0x5e0183c032980802e060f00c041600825cde540f00cdc0200b9be381e019b8040172f0183c03010049ce000f00c60020084188e060f0ec060200b9be321e37008022170011c0c1e0183002c000f00c04560084180c1e0180802104ab9bc3c03370080318737878066e010052ee6f0f00cdc0200949cde5337008020949b800de1e3723802c36
  | 7, 1, 1 => 0x379043c6e0084c42e00030787c30010058006f019b8042f04b01916570f00c040170315c3c3e0180802e470307806020084dcde1e37008022159b9bd161e3700802217000000c570195802ad10315c3c0301005cde4137008022104b9bc3c3e3700802217378797a6e0100442e0003078068e0100580c1e0194c041600b800de943700802936
  | 7, 1, 2 => 0x1bd446e0100412c6f0f00cca6e2b005cde570f00cdc013338183c030100442c37000183d080180802c6f0f00cdc0200c85c001e018082c0108300000060a00c0401537878066e4012802e00030780602009818de1e019b8021349b8183c032980802097378f8066e0084c12e6f0f250dc020099dc001e018080210353000de41299b802136
  | 7, 1, 3 => 0x183ca30180802c062b878063001005c000654078060200b0000c1e18008ac0160007806020082420c0003078060200a818aa0620878060200b800de6e0084c42096001bc066e40004fec00030792803010058de410f14cdc2000b9bc3c3e37128020972a8183c030100420e000315c3c02008858de57019b8040104b8003c0301004207d6
  | 7, 1, 4 => 0x37905286e0100412e6f0f0f9286e01005cde1e019b91c0159b9bc3c6e010800221700018d81e0180802c00030780680010058de1e019b8040194b8000c1e018080267637879bc033700802e6f37238040110825c00060f364060200b1bc3c03370b00267700018521e1d80c02c060f118060200841c0000238ec060200a8003c032980802106
  | 7, 1, 5 => 0x307806020082526e00032203c03010058de415194cdc0200b9bc3c033712802b37000183c3e2980802c5503078060200885c006f0f00cdc0203b000aa060180802096378797a033712802e0620878060200841c0000030787c4a00a9bc3c6e470042621703078763e0180802e060f00c0401049fdc0c1e1d80c04dd00b9bcdc022500442097
  | 7, 1, 6 => 0x183c3b0100442c000307860020b005800060f008022143b1bc3c0337238ac0170011c0c1e0900802c6f019b8040143825cde033700a180104b800000614878060152a9780c1e0180802e002a8183c030084d8de41299b8040133b800bc062b8780601637c18066e0100412e003f07806020084180c1e01808020922380000060f11804015
  | 7, 1, 7 => 0x315c3c030100412e6f0f00cdc0109a1dc00062080c040104b0000c1e5e80c04016000183c910180802c00000183c1d0100540c1e1d80c045600b8183c03010044210737878066e9880802e000307860021e0058de1e019b8400110b8000c030100412106003440c1e0180802c003780cdc20008258de9437008022104b9bc066e01004cc097
  | 7, 1, 8 => 0xaa1e1800802a0037904dc0200a0d800060f0c0a60200b1bcdc800100442097000183c020084c42c5e03078060200841c00060f0c0040104b0000c1e0180426106379b8040110824cee062b878065301005c00060f00c040159b0183c3b018c0040172a8183c030112802e000322c3c0301005800062080ca60200b018821e0180802217
  | 7, 1, 9 => 0x37a2c82533700802e6f441b8040110825c000601808022104b0183c0301128021073787a2e6e0100442e6f208f8a66e01005cde033700802095cb8183c0318008021370307838031800802e6f2b878dc5600885c006f441b8040143b1780c1e01874040172f018821e0180802e00031043c030084d88e5503078060200b9bc06533700426097
  | 7, 1, 10 => 0x37878066e0084ca4e6f44078dc0109885d48060f00c040104b9780c1e0180802217000183c030084c42c6f0f1b80401109fdc005e0300c040104b000000601804260950307876030105802e4703078060200841c00000f0c004010829bc3ca3019b8ac017031043c030112802e6f019b802136d825c00570f00c04010831bc066e0100412977
  | 7, 1, 11 => 0x379503c033700426e000300c044a008258006f0f00cdc012930183c3b01808020973795c066e2b0052ee6f2094cdc022b005c005e03078060109b1bc3c03373fc04017379057a033700802e6f0f00cdc0200cf1cde3e37008022104b8000c1e1800802686002d00c1e0180802c00032fc3c03010058de1e019b802134bb91c0c410f00c04017
  | 7, 1, 12 => 0x307806020084c12e6f019b9004a00825c0c1e0180802213039bc3c533700802677000183c020088586c4703078060200885cde033700802c304b9bc066e0084c1293737878066e10004cee6f0f1b8021310acdc00bc03078060200b0008e060180802096000000c1e01004c0a6f0f0f8dc0109885c8e060f00c04011d38183c3b0194c04017
  | 7, 1, 13 => 0x2840c1e0100442c002f0182803010058aa060f244060200b8000c9401808020960007876030100420c472f0183c0301005cdefb019b8040104b8008e060f00c021363787928033700802e6f2094cdc0210005c0c4136078060200b9bc3c03370b004017379b804560088412e060f00ca6020084dc0c410f00c040133b8000c1e01808027d6
  | 7, 1, 14 => 0x378f9286e0100412e0003078060109a81800c703078060200b0000c0340008020960007806020084c20c6f019b8040141825cde410f1b8040143b91c0c1e018089401737878066e4000802e6f0f00cdc020099dcde57019b8021304b8000c1e23008021063787946033700802e000315c3c30010058de410f00cdc0203b9540c1e1f00c04017
  | 7, 1, 15 => 0x18ae1e0195802c6f0f378066e0084dcde41299b8040104b9bc3c3e299b80401737a2c3c033708002e0037878dc4a00acd8de410194cdc2000b9bc7c033712802097030787c030100420e002a8183c02008858001e019ac04010831bc3c9437008029373780cdc02a380412e6f2080cdc2000825c00060f00c04016db1bc066e0139402097
  | 7, 2, 0 => 0x3780cca6e0100412e6f0f1b8040133085cde88019b8040133b8000c1e0180802686379043c533700426e5503078063001005cde1e019b8042f04b81916410f00c0401700018fc1e0180802c000307a2e030100580c410f0f8060200b9540c1e01808ac01737878a66e0100566e6f0f00cdc0109a0dcde8b0f14cdc0200b9bc3c033700427487
  | 7, 2, 1 => 0x37a2c3c033700802e00030f8060200825800060f0ec600200b000de033715802976000000c412980802a00031043c020088580c1e01808ac010839bc3ca237008020973794cdc020088412e6f2080cdc0200825cde1e5e80cdc0200b818ae1e1d80c04017000183c140180802c00030780401108418006f0f1b8400110b1bc3c033752c04017
  | 7, 2, 2 => 0x37878a66e0084c42e000f00c0401082558de1e37004262104bb44bc060f00c0401737878066e40004fee6f0f1b91c0200a1dc0c1e018c00401083818821e01808ac0173780cdc010999812e0003078060200911800002f078061600a8000c1e0180802936001ec0c1e0180802c6f0f00cca6e0084dc0c1e1f00c040110b9bc3c033700802b37
  | 7, 2, 3 => 0x31043c030108002e6f0f1b802136d885c0c1e0180802103538000c03011580209637878dc02008852ee6f2095c066e2b005c000003008022104a8000c1e1800802136000183c1c1800802c550307806020b005c00470f0ec060200b1bcae03329b8ac0172f0183c3e0180802e00030787c030084d80c410f00c600200b800bc060f07404016
  | 7, 2, 4 => 0x316c3c3b0180802e060f00c041600841c005e03078040110b0000c1e0184804016000000c1e0084c42a000300c6002008258aa060f00ca60200bb448e060f00c040170315c3c03010052ee5503078060200825cde410f00cdc012938183c030115802217
  | 8, 0, 0 => 0xde41299b804016001bc821e370080221737a2c821e019b804018001bc3d17019b804017379043c3e019b804018001bcae1e019b8ac017001bc3c033700802db7001bc066e4000802097000000c1e0180802136001bd28033700802097000000c1e1d80c040163787806533700802138379043c03370080267837878066e0100426098001bc3c6e0100442c37001bc066e0112802097
  | 8, 0, 1 => 0x379043c03299b804018379043c03370080209800000aa060f00c04016001bc3c6e0112802217001bc3c6e470080221700000de1e37004262163795c3c03370080297837878066e0115802218379043c033700840018001bc066e011580209700000de6e0100442096001bc3c3e019b802137379043c0337008ac018001bc3c033700802937378787c033700802218001bc7c033700802097
  | 8, 0, 2 => 0x37878066e0112802098001bc3c03370080297737a2c3c3e019b804018001bd101e3700802217000000c1e0180802216378787cbd019b8040180000000060180802095001bc3c03299b802137001bc3c033700426097000000c410f00c04016001bc0653370080209737878066e0100442098000000c1e018080210600000de1e019b840016001bc3c033700802667001bc3c033700802877
  | 8, 0, 3 => 0x1bc3c6e0115802217001bcae03370080209737878066e4000802098378794603299b804018000008e060f00c04016000000c1e01808940163787928033700802098001bc066e010041293737904ae1e019b804018001bc3c3e37008022173795c3c03329b804018001bc066e01004127f700000bc060f00c040160000000060f00c02135001bc3c033700426db7378787c033700802b38
  | 8, 0, 4 => 0x37878066e0115802098000000c1e1f00c04016001bc3c533700802217001bc3c6e010044209737878066e0100442878001bc3c03329b804017379043c033700802138378787c03299b804018378787c033700802098001bc821e299b804017001bc3c3e019b894017001bc821e019b840017001bc3c033700802837001bcae1e019b802137001bdf61e019b8040173795c3c033700802218
  | 8, 0, 5 => 0x1bc3c94019b804017001bcae1e370080221737878066e0100442c38000000c1e018082c016378780653370080209837a2cae1e019b8040183795c3c3e019b80401800000de57019b8ac016001bc3c033723804017000000c1e018c004016000000c1e01808ac0160000000060f0080221537878066e0100426218001bc066e0100426097001bc3c03370042666737878065337008ac018
  | 8, 0, 6 => 0x379043c0337008022183795c3c033700802098001bc82033700802097001bc3cbd019b804017001bc3c6e010044287737878066e0100412938001bd101e019b80401700000001e0180802105001bc3c3e299b80401700000de1e1f1b89401637878066e01004127f8001bc3c033720004017001bc3c033700802677000000c1e0194c04016001bc3ca3019b804017000000c1e0180802096
  | 8, 0, 7 => 0x1bc3c03370042621700000de0337004260960000000060f0c004015379043c033700894018000000c570f00c04016001bc066e0100442097001bc821e019b802137001bc3c6e01004262173795c3c03299b804018001bc3c033700802b37001bd161e019b804017001bc8203299b804017
  | 9, 0, 0 => 0x1bc3c0337008ac017001bc3c6e0100442c6f0f0f8066e01005cde1e019b8044a00b800de1e019b80213637878066e0100442e003780cdc02008258de410f00cdc0200b9bc3c0337008021373795c3c033700802e00000183c03010054de1e0194cdc0200b9bc3c033700802097
  | 10, 0, 0 => 0xde1e019b804016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55a536258a63dffffffffcf0f80e00dde736ed8e7fdfc5518ff05f1ffe00aaffc9fa0fff200ccc624ec8c7c9f055a536258a63d8c0018c930f180200
  | 0, 1 => 0x55a536258a00c00ffffffff8ffff8cffe736cf0e7fdffccc624ec8c00800aae700ca0e7f1ffccc624dc7c0380f0018c90001ff3ffaae700fa0e001ff
  | 0, 2 => 0xffe736fffe03c0fccc624cc0c0080055a53635fa63d8fffe736ef8e00c003339db13738360faaffc9fa0f8020055a536258a63c0000000030f07f1ff
  | 0, 3 => 0x55003635007fc00ffe736fffe00c00aaffc9ea0ffc200eeffedee8ffcbf0dde736ed8e63d8c99c612e97c7c40faa5ac9da759c273aaffc9fa0fff3ff
  | 0, 4 => 0xccdeedec8d80a0000000020800000000000020807c1f0ccc624ec8c7f9ffaaffc9caff803ffccdeedec8d83a0f55003605f000dffccc624ec8c7c800
  | 0, 5 => 0x55a536258a7fdfc0018c91071ff3ff99c612d97c0340fccc624ec8c7c9ffffe736ef8e7fdffaaffc9fa7fff20fffe736ef8e7cdf02218c912719c273
  | 0, 6 => 0xffffffef8ffce00ffe736ff8e00c00dde736cd0e00c0055a536258a60d80dde736edfe7fd8f11001211700340f55a536258a7fdffaaffc9ca0f80200
  | 0, 7 => 0xddc636ed8c7cdf0eeffedfe8fffbf0ffe736ef8e63d8c88c600c80c00000ffe736cf0e00c0000000000007f1ff55a53635fa7fdffddc636ed8c7cdf0
  | 0, 8 => 0xffffffffff80e00aaffc9faffff3ffffffffcf0ffcff00018c90001802000018c910718320fffe736ff8e00c00ffffffffffffe00aae700fafe00000
  | 0, 9 => 0xffe736cf0e00c0000000010700300fffffffff8ffffffffe736fffe00c0fccc624ec8c7c9f088c600e80c7c000aaffc9ea0f802000018c930f1ff3ff
  | 0, 10 => 0xffe736fffe7cdf0ccc624ec8c00800ffffffff0fffe00ffffffffff83e00aae700fa0e000003339db137383600550036050000dffaaffc9ca0fff200
  | 0, 11 => 0xccc624ec0c7c800ffffffef8ffcff03339db137380600aa5ac9da7580203ffffffff0fffe00aae700ca0e00000ffe736ef8e7cdf0ccc624ec8c00800
  | 0, 12 => 0x1ff332112137200400aae700fa0e7c00088c600e88c7c1f0ffffffef8f80e00aaffc9faffff20088c600e88c7c000550036050000c00
  | 0, 13 => 0xffffff800000000f0f8384f0f80e00aaffc9fa7fff200ffffffcf0f80e00ccc624fcfc7f9ff00000020807c1f0aaffc9fa0ffc20055003635f07fdff
  | 0, 14 => 0x7f1ffffffffff8ffffff3339db1373837ffffffffff8f80e00ccc624ec8c7c80000000000f07f1ff55003605f000c0faaffc9fa8fff3f0
  | 0, 15 => 0x7c1f0ffe736fffe7fdff00000030f000000550036058000df0ffffffffffffe000018c930f1ff3ff55a53635fa63d8caaffc9fa0fff20f
  | 1, 0 => 0x55003605f000c00aaffc9fa0f802002239c912738320faae700fafe7f1ff5518ff05f1fffff55003615f003dff550036057000c0fccdeedec8dffbff
  | 1, 1 => 0x18c910719c273ddc636edfc7cdffeee724ee8e7c9f03339db1373ff7ffffffffffffffff0aae700ea0e7c000eee724ee8e00800ffe736fffe00dff
  | 1, 2 => 0x18c900018320fffffffcf8f80ff000000030007f000aaffc9fa0fff3ff0018c90001ff2000018c90001fc3f0ffe736ff0e00c0055003605f07fdff
  | 1, 3 => 0xffffffff8fffe0055a536258a7fdff55003605f000c00ffe736fffe7fdffaaffc9ca0fff3ff55003625807cdf0ffffffef8ffce00ffffffff8fffffc
  | 1, 4 => 0xeeffedfeffffbffaaffc9ea8ffc3f0ffffffdf7f83e0fffffffcf0ffffffeee724fe8e7c9f0aaffc9fa0fff3f0ffffffcfff80fff3339db030380600
  | 1, 5 => 0xffe736ff8e7cdf0ffffffdf0f83e00aaffc9da0f80200ccdeedec8dfcbf0aaffc9faffff3f0ffe736fffe00c00550036050000c00ffffffffff80e00
  | 1, 6 => 0x55a536258a63d8cffe736ef8e7fdfc00000000f0001ffffffffef0ffce0011001201700040f55003635f000dffffe736ef8e00c00eee724ce0e00800
  | 1, 7 => 0xffe736fffe00c00ffffffff8fffff0eee724fe8e00800ffffffff0f80e00ffffffcfff80e0055003605f07cdff0018c90001ff3f055a536258a63d8f
  | 1, 8 => 0xffffffff8fffff0440024040000800ccc624ec8c7c9ffffe736ef8e7cc004400240480009f01118db11718360faaffc9da7f8320fddc636cd0c00c00
  | 1, 9 => 0xaaffc9fa7fff3ffaaffc9faff80200fffffffffffff8faaffc9ca0ffc3f0aaffc9ca0fff3ff7739ff177383e0f3339db13738360055003635f000c00
  | 1, 10 => 0xffffffdf7f80e00ffffffdf0f80e0000000010f0031ff0018c90071ff3ffffffffffff80e00ffffffffffffffffffffffffffcff0ffffffffff83e0f
  | 1, 11 => 0x30f07f000bbffdbfb7fff600ccc624cc0c00800aaffc9ca0f802002239c912038320055a536258a63d8feeffedce0f80a00aaffc9ca0ffc200
  | 1, 12 => 0x3339db13738060088c600f8fc7f1ff88c600e80c7c1f0dde736fdfe7fdff55003625f07cdffccc624ec8c7c9f0ffe736ff0e7cc0000000010707f1ff
  | 1, 13 => 0x55003605f000df0ccc624ec8c7f9ff0018c90001ff3f00018c900018020077a536378a63d8cdde736ed8e7fdff55a53625fa63d8f0018c9000180200
  | 1, 14 => 0xffffffcf0fffe00550036058000c00ffffffff8fffe003339db1373ff7ffccc624fcfc7f9ff55a536258a63dff00000030807f1f0bbffdbdb7f8360f
  | 1, 15 => 0xddc636edfc7cdf0ffe736ef0e00c00ffe736fffe7cdf0aae700ea0e00000ffe736fffe7cc00dde736ed8e7fdffaaffc9ea0fff200eeffedfe8f80a00
  | 2, 0 => 0x18c90001ff3ffeeffedfe8fffbffeeffedee8f80a00ccc624ecfc7c9ffffffffff0fffe00ffe736fffe7fc00bbffdbfb0fff600ffe736fffe00dff
  | 2, 1 => 0xaaffc9ca0f802000018c90001ff20000000000000000f88dec9e80dff3fffffffffffffce00ccc624ec8c009f0eee724fe0e00800eeffedfe0fffa00
  | 2, 2 => 0xeeffedfe8fffa0000000030f07c1f05518ff050180e00ccdeedcc0dffbff110012010000400ffffffff0ffce00ffffff920200000000000000000000
  | 2, 3 => 0xccc624fcfc7c9f000000000000300fccc624fcfc00800ffe736fffe00c0f55003635f000c00aaffc9fa0fff200ffe736fffe00df01100120170005ff
  | 2, 4 => 0xffe736cffe00c000000000000001ff00000030f07f1ffffffffef8ffffff332112030200400ccc624fc8c7f9f055003605f000df0ccc624cc0c7c9f0
  | 2, 5 => 0xfffffffffffce00ffe736cf0e00c00ffffffffffffff0aaffc9faffff3ffffffffff8ffcff000000000f0000001118db01718360fffffffffff80e00
  | 2, 6 => 0xffffffffffffe00ccc624cc8c009f0eee724ce0e00800ffffffcf0f80ffffffffffffffcff0ffffffef8ffcff0ddc636edfc00c00eee724fe0e00800
  | 2, 7 => 0x88c600f80c7f000ffffffff0ffffff00000000f0001ff0018c90001833ffffe736fffe00c003339db130383600000000107000000ffffffcf7f80e0f
  | 2, 8 => 0x88dec9e80dff200ffe736ef0e7cc00eeffedfe8ffcbf011001201f0005ffccdeedfcfdffbff0018c900f1ff3ffffffffcf0f83e0fffe736cf0e00c00
  | 2, 9 => 0x2239c902038020000000000700000fccc624ec8c7c9f0ccdeedcc0d80a00ccdeedec8dffbf000000030000000044002424807c9f0222100120200000
  | 2, 10 => 0xaae700fa0e7f000ffffffcf0f80e00aaffc9fa0fff20f1100120170004001118db0171ff7ffeeffedce0f80a0011001231f07f5ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7f000ae3fdfffffff0f6ff7fdfccfff6fc9fffdfcffffc00ffff702000ffc0f00fff000ccd6a4fc9d7c9f000ad76000ae3d8c00fffff09ffffff
  | 0, 1 => 0xad76000ae3d8c00fff6f00fffd8cff00000f6000000ccd6a4fc9d7c9f000003f000000fdfccd6a40c0d749d000ffff000ff7fdf00003ff00008fdf
  | 0, 2 => 0xff0000fff008020ccd6a40c0d749d000ad76000ae3d8cff0000fff00802033295b03628360f00ffc0f00fff00000ad40000ae3000000000f09008020
  | 0, 3 => 0xff003fff6008fdfff0000fff00802000ffc0f00fff000ccffe4fc9fff9f000fff6000ff7d8c33d69bf36d7c60fff5289fff51c27300ffc0f00fff000
  | 0, 4 => 0xcc295bfc928b62f00d6a4f09d7c9f000d6a4f09d7c9f0ccd6a4fc9d7c9f000ffc0009ff7020cc295bfc928b62fff003f0ff000fffccd680fc9d7c020
  | 0, 5 => 0xfff6000ff7ddc00ffff000ff7fdf33d69b036d7460fccd6bffc9d7cfffffd6a4fffd7c9f000ffc0f00fff000ffd6a4fffd7c9f0ff0009fff008273
  | 0, 6 => 0xfffffffffffffff000000f00008000ccfff60c0ff7ddc00ad76000ae3d8c33fffff36ffff8f33001b03600060f00ad76000ae3d8c00ffc0000ff7000
  | 0, 7 => 0xffd6a4fffd7c9f0ccffe4fc9fff9f000ad76000ae3d8c00d680000d74000ff00000f600000000000000000000000ad76000ae3d8cffd6bffffd7cfff
  | 0, 8 => 0xfffffffffffffff00ffc0f09fff020ffffff0f6ff7fdf00ffff000ff7fdf00295b00028360fff0000fff008020ffffc0ffffff020000000f09008020
  | 0, 9 => 0xffd6a40f6d749d000000000000000000fffff00ffffdfff0000fff008020ccd680fc9d7c02000d680f00d7c00000ffc0f00fff00000fffff09ffffff
  | 0, 10 => 0xffd6a4fffd7c9f0cc0000fc9008020ffffffff6ffffdfff2940fff28b020000000f00008000332940036283000ff003f0f6000fdf00ffc0000ff7000
  | 0, 11 => 0xccd6a4fc0d7c9d0fffffffffffffff33295b03628360fff0009fff008223ffffc0ff6fff000000000000000000ffd6bffffd7cfffccd680fc9d7c020
  | 0, 12 => 0x3f000000fdf33000003600000000d680f00d7c00000d680f09d7c020fffffffffffffff00ffc0f09fff02000d680f09d7c020ff003f0f6000fdf
  | 0, 13 => 0xffffff00405214af0f8380f2fa5e9500ffc0f00fff000ffffc00f6ff7000ccd6a4fc9d7c9f0000000f0900802000ffc0f00fff000ff003ffff008fff
  | 0, 14 => 0x3f000000fdf00fff6f00fffd8c33297f036283fdffffffffffffffffccd6a4fc9d7c9f0000000009000020ff001b0ff00062f00ffc0f09fff020
  | 0, 15 => 0xd6a4000d749d0ff0000fff008020000000f09008020ff003f0ff000ffffffffffffffffff00295bf0928b62f00ad76000ae3d8c00ffc0f00fff000
  | 1, 0 => 0xff00000ff000020002940f0028b000002940000283000000000f09008020ffffff0ffff7fffff003f0ff000fffff003f0f6000fdfccfffffc9ffffff
  | 1, 1 => 0xff5289fff51c273ffd6bffffd7cfffccd6a4fc9d7c9f033295b03628360fffffe4ffffff9f000d680f00d7c000cc0000fc9008020ff003ffff008fff
  | 1, 2 => 0x295b00028360fffffff0ffff7fff000000f0000800000fffff00ffffdf00ffc0000ff700000ffff000ff7fdfff0000ff6008000ff003f0ff000fff
  | 1, 3 => 0xfffffffffffffff00ad7f000ae3fdfff003f0ff000fffffd6a4fffd7c9f000ffff000ff7fdfff003ffff008fffffffc0ffffff02000fff6f00fffddc
  | 1, 4 => 0xccffe4fc9fff9f000ffc0f09fff020ff295b0f628360fffffff0f6ff7fdfccd6a4fc9d7c9f000ffe4f00fff9d0ffffff0ffff7fff33295b03628360f
  | 1, 5 => 0xffd6a4fffd7c9f0ffffff0f6ff7fdf00ffc0000ff7000ccfffffc9ffffff00ffc0f09fff020ff003ffff008fffff00000f6000000ffffc0ffffff020
  | 1, 6 => 0xad7f000ae3fdfccfff6fc9fffdfc000000009000020ffffffff6ffffdf33001b03600060fff003ffff008fffffd6a4fffd7c9f0ccd6a40c0d749d0
  | 1, 7 => 0xffd6a4fffd7c9f0ffffe4ffffff9f0cc0000fc9008020ffffffff6ffffdfffffff0ffff7fffffd6bf0ffd74fff00ffe4000ff79d000ad7f000ae3f8f
  | 1, 8 => 0xfffffffffffffffcc00240c00009d0ccd6a4fc9d7c9f0ffd680fffd7c020cc00240c90009f033295b03628360f00ffc0000ff7000ffd6bf0f6d74fdf
  | 1, 9 => 0xffc0f00fff00000ffc0f09fff02000fff6f00fffd8c00ffe4000ff79d000ffc0000ff7000ff297f0f6283fdf33295b03628360fff003ffff008fff
  | 1, 10 => 0xffffff0f6ff7fdfffffff0f6ff7fdf00000000900002000ffff000ff7fdfff295bfff28b62fffffc0ffffff020fffffffffffffffff295bfff28b62f
  | 1, 11 => 0xf0900802033ffc0f36fff000cc00000c000000000ffe4000ff79d000294000028300000ad76000ae3d8cccffe40c0ff79d000ffc0000ff7000
  | 1, 12 => 0x33294003628300000d680f09d7c02000d6a4f00d7c9d0ccfff6fc9fffdfcff003ffff008fffccd6bffc9d7cfffffd6a4ff6d7c9d0000000000000000
  | 1, 13 => 0xff003f0ff000fffccd6bffc9d7cfff00ffff000ff7fdf00295b00028360f00ad76000ae3d8cccfffffc9ffffff00ad76000ae3d8c00ffc0000ff7000
  | 1, 14 => 0xffffff0f6ff7fdfff003f0ff000fffffffc0ffffff02033297f036283fdfcc0000fc900802000ad76000ae3d8c000000f0900802033295b03628360f
  | 1, 15 => 0xffd6a4fffd7c9f0ff0000ff6008000ff0000fff008020000000f00008000ffd680fffd7c020ccfff6fc9fffdfc00ffc0f00fff000ccffe4fc9fff9f0
  | 2, 0 => 0x295b00028360fccfffffc9ffffffccffc0fc9fff020ccd6a4fc9d7c9f0ffffe4ff6fff9d0ff0000fff00802033ffdbf36fff60fff0000fff008020
  | 2, 1 => 0xffff000ff7fdf00ffff000ff7fdf00001b00000060f00fffff00ffffdffffffffffffffffcc0024fc90089f0ccd6a4fc0d7c9d0ccffe4fc0fff9d0
  | 2, 2 => 0xccffc0fc9fff020000000f09008020ffffff0f6ff7fdfccffff0c0ff7fdf33001b03600060fffffffff6ffffdfffffff00405214a00003f000000fdf
  | 2, 3 => 0xccd6a4fc9d7c9f0000000000000000cc0000fc9008020ff001bfff00862fff0000fff00802000fffff00ffffdfff0024fff0089f033003f036000fdf
  | 2, 4 => 0xff00000ff00002000000000000000000003ff09008ffffffffffffffffff330000036000000ccd6a4fc9d7c9f0ff00240ff0009f0ccd6a40c0d749d0
  | 2, 5 => 0xffffc0ffffff020ff003f0f6000fdffffffffffffffff00fffff09fffffffffffffffffffff00000000900002033295b03628360fffffe4ffffff9f0
  | 2, 6 => 0xffffe4ffffff9f0ccd6a40c9d749f0cc00000c0000000ffffff0f6ff7fdfffffe4ffffff9f0ffffe4ffffff9f0ff0000fff008020cc0000fc0008000
  | 2, 7 => 0xd680f00d7c000ffffffff6ffffdf00003f009000fff00297f000283fdfffd680fffd7c02033295b03628360f000000000000000ffffff0f6ff7fdf
  | 2, 8 => 0xffc0f00fff000ffd680ff6d7c000ccffe4fc9fff9f033001b03f00062fccfffffc9ffffff00ffff009ff7fffffffff0f6ff7fdfffd6800f6d74000
  | 2, 9 => 0x2940000283000000000000000000cc0000fc9008020ccffff0c0ff7fdfccffe4fc9fff9f0000000f00008000cc0024fc90089f0000000000000000
  | 2, 10 => 0xf00008000ffffe40f6ff79d000ffdbf00fff60f33000003600000033ffff036ff7fdfccffc00c0ff700033001bf3f00862f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 343 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 343 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 343 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 343 then wireAt i else 0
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
  | 4 => 7
  | 5 => 902
  | 6 => 2072
  | 7 => 1336
  | 8 => 420
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf856492bd7c254dda73809d981907bfd62ccedac5a04bfd807d9de67
  | 5, 0 => 0xeff70ad0ef5eb900eaf9bbc0e3de3b90e12ee140dfacba10dd5b4af0dd0c5550da84f350da683430d903fd60c7904d20c3dfa730c2fabee0c2018750b9d655b0b9098670b8e1c7d0b7a428f0ad05b650aba348e0a81cc9e09d85023099a4eb60993ff030982feb0088febb208688959084c5fbd080e0d550779097c075940630737ca9e06e85b2606409aa505f3d8be05d7fbe905d755d605ca4b1605936e220526977c04d722d3047a87010460d7b204588ef804202c6403f97aa703e13c0803b3a84d03a6caa1034ce8ce0348e9d302c977880288af90025865c6020d3e1e01d3a6470159d0ae011411fd0053781400432c8f003b16e5002bab10001ca2f5
  | 5, 1 => 0x22c62ead22bc7003220f29a4219d24ff215bd8712143d2de212dfe9320b5e8e51fb6da741f7647921edf0e491e2ae1cc1d2f842a1d03bf4f1cb9e6a71cb282ac1c4d70fa1c340a211bd66be21bb776021bb5471e1abbec4e1a8f7d9b1a1f45e81a1763221a0a68fd19764f8c190d474d18e169f218a09148188bb44a1865d0571846cf2b180764f617c48e1e178ce7b6178358db177c21121762ae8c16acf98116a03cb515dac42b15d3e95d1596297714a25f7814452a32142e2bb513b5229d13863177134f660f132ed120130562c812afadf212ac1e0612a909af1266a81c11fbd5ad116ceb4b10c2c21f10822bf21074a030106eae9b0f92999c0f058807
  | 5, 2 => 0x386c9cad378128a4374d70cc3631f98e344e16cf34404ac333c1b6e833b6c3d633895454334b22d4333e5fe432fb89c932cffdc631e3118a318fb298316a1dd13102a67f30994b3b3049cfc22f94d3002f8874d12ee649382ebbe3172e8b395c2e4669e02e3e88b72dd77f862d7fa0b12d51eb642cee62c72cebd7e72c938a042c6e5d8c2c1893f82b2652ec2ab853162a9ce79d2a06d34c2957bec0290f52da28da3cd62829992228153ffb27d7908d277c1a09272a9ba5271efeaa26d56a5726b841d82688452b2670e80626381b4725dd1f3c25bbe67e258fb71124a73460245e6a9c2453fd8a23f2dc5723b0339a23a38cba23653ec92361b34222e7785d
  | 5, 3 => 0x4a1a02cb49d96cef499f2ffa4988fb734984a7ee497655c24963597d4946bedc4925939d48f94e0a48e081a248df777c48dd71c948ce0d66485854ef47eb9cb1472f470646e5490246c81f5d4653c3c9460964a5455cdac543a420e543851fb94374772543681075430b4a2042b6e73d42b6328342ae2edf42996b6d42903a9a425c9ea94225d8f941f9f8bc41f18db041ba4d6741525732412b7f81411f982e40fd99e440fa09f8407b441c3feac2583f450b1e3f43f3773f1727b33efbc18c3eab19ae3ea31d7f3e5c29773e38c1743da70bc03d1177253b0350da3ae43c9a3ad0facf3aa0b5413a3983553a3117e13a235c7e39eb514d390376a638c429a6
  | 5, 4 => 0x5ad8126b5aa18ad55a75c24e5a4f1db25a328b1359fa33a559bf8fee59b9fa8f597143285924f67057bba1d657b44f69579351ca5792c112575d44f9573c84f157197c31570ce48c570a3353569904415693c39555f16d1b55a0b926556f13725486073954769a135448a723532bc32452f2000e5284b21851f4fe9451b32abb516dd10351286cda5113de2550f8db1650d82ae850816860504c06125020afd64fd54f834f6f2c854f5a66454f1bd52a4edc17bd4e3c5a514d653dd44d57595b4d4ade2c4d181d504d0bc2944cfa2ea74cbc0ed74c6ce73f4c2248064c06a7534bc448834bbec71e4bac047a4ba3f0fa4b10f8f84b05aa6a4aa6ca264a38ca50
  | 5, 5 => 0x6c471aa46c2599ac6c01834d6bb84cbe6bb45e216b1f44d16b0938326a38c8696a35f3816a10abe06a07e0d56a04d5b568b8ea0868907dad685feeb6685bd57967cdd84a67a0ecbc66f70d6966ae228d6691a6036665c03c664d586766453a8b6600556c65867fd36561ad0c6526029864a203866441c73463bbd003636bca68627aa6fa62213fa66187cbb760e5bbde60a85b10609f0243606aab1d600999c65ffa736a5fb2f7b25f93d0405f4b5ede5ef6404e5ef19cc15ec9d89e5e37b54c5e2bc4c85e2834dc5e06e3825d9fbba05d339f935cce03265caf71d15c906f985c8ceb165c41b5a95c40f70d5c3254645c0669465bd7857c5b3c4eb95af9e2fa
  | 5, 6 => 0x7bf80ef87b481a997b2de61e7b152c6a7b13a0117add878a7a8975f279e49fb579888ced791ef95c79198d66791772bd790857ea78f49fef78edcfde7871d957786a799d7867f358784ff94578344c63781ca73877e3730077cb72c4778f5752776171b57713384c7711450176ddd40176a73a4076143acf75d33c547582ea22754893ea74e9564d749710997402bbef73129876730e39877303987c725b6bc77223999071c20d1371b4321d7198dfce717443d4716320ac70cbd50e70a8e4146fe7717d6fe46c0c6f32ec426f04c4fc6ee1559f6e5a6b0e6e3082406dbd6a896db2be0f6d72d5776d57478b6d4158f16d3644e36d0f5c006ce7d6946c4c1588
  | 5, 7 => 0x8e3382718e2bc3378d75c1f58d7040908d2602848cf9276c8c84e0ec8c19befa8bf613068beda7928bb969de8b8bc8008b3c4c578aef69738acc4db58ac956298ac33ba18abcf6438aa3f22f8a6846e68a3c4741898d30d488e0c07888895c6187d64d17872a7ac8872611b28724c9c686ee826686c66ce98629b2da85a0c9808580cca6852038a084d83b6284aa5d2d8469936083288a2182d111a082965efe820369dc81bd7e0081b2673c8196708c815e2684810a22d68100aa20804931e9801055907ffdf83e7fc67ecf7f5717e77f336eec7f0821657ee08fdb7e84fd1a7e7213fb7dcefc527dc8fcac7d2cd8c87cc0814b7c69c7ac7c66bd687c2536c7
  | 5, 8 => 0xa22682d7a21c248fa1c2e9a9a183f406a1118ce2a101ff5ea0de9dbea06867afa0044bfe9fd561279f36a4059f04a1bf9e41e90a9dc392fe9dac3e8a9d99bc559cd7305c9c84f1669c00aa019b1d86119b05db579af8b8ee9aeb435b9adf993b9a9a017a9a72b5379a4468249a177e8099b2202f99a2b309996ed2ce9876457d986e47189826272297c57a6a9799c2669755e01097505eab973b81e4970a14ac96f6d3a8967d1cc2965482c895fa2095942f1993941787d393bb575a93385ed19323d01c92c3811092840fb691e5417a91cb69769119570890e75ea1906a8cdf902f75848fe08f768f64e3468f21d2228ee505c28ebbaf248eb8970f8e7cd936
  | 5, 9 => 0xb5a2436db51fbef3b5138a73b4af943ab49edf85b482cefeb3ec2687b3c70bb1b3b4bda0b3a8d1c5b36e2492b2d158c3b25f2bb7b2501b1bb24cad46b1ff86eeb179043bb16be1d2b1669d9db0d2ca11b0407437b02ae416aff0f7a8afc2d578af55d7b5af30eeabaec03fd7ad04e51facb38bf0ac9c7712ac812b23ac760889ac487364ac2cadafabe6c1f3abc22552abade734ab768a40ab2fdd58aa4dc2c1a9c34da8a98f31cfa9387d40a91bd276a89198aca8809aada87cb018a7fed1d9a7f74ef2a7a2543fa79d7453a76ce54ea7677958a7638755a70eee35a66c36aca54c4753a52bbff3a42c206ca3b18e45a337b8aca2e4fc8ba2d798ffa2bd6d1d
  | 5, 10 => 0xc6bb2326c6b4b231c6a7561fc65bd69fc62993e9c5f1f095c5b2eefbc57a9d61c5754adfc548e1d2c5290fe6c514e5cbc4a4373ac49b1032c495a43cc424be01c414fd16c40ca8d1c3a66283c31a14cdc2ac0606c270a505c26573c5c26354e7c259ead7c117f3bbc0e2f32bc074338fc013276fbfd05763bf989d74bf54448fbe39f174bde43bccbd9df24dbd606559bd440a38bd3dd815bd22677ebcec7283bc0784fdbbd581f4bb937fd0bb902259bb1849e1bafadf32bac483cfbaaf0318ba9dfd4bba327e19ba261e33b9ae6612b8d35e61b8c2be73b7ef7a84b7e32e4bb7c82c5eb7c3317ab78784bdb7346394b6b9540eb68f39a2b5ddb9d8b5a5e4c3
  | 5, 11 => 0xd9af9947d9aebb3ed92b1d8ad91a06a3d78669b6d76076e2d6612326d658b04ad656974bd62a4632d5afc24dd50cdcbad50ca86cd4cf5c4bd4cd6813d4cc1d0dd4a59937d4781418d43ac39ed434ae15d4057337d3e3391bd3d75812d3747852d31ab635d2f75098d2a0e09cd1e4bcc9d19dec9dd1763f80d0f35c30d0b7e0f6d0aaf2e2d09c4f76d08a97e1d06a1081cff56f1fcfb753f2cf716ee2cef12b5bceb715e3ce4583b9ce3d5b05ce234d19cdc9dbd1cdb0cc8cccd48070ccd0f084cc41ef00cb4295a5ca80a9a4ca46407bc9c9d29ac980a670c95c668dc901e38cc854a317c8390bc7c814f785c7ff7d13c7c341f4c7894bf2c72ea25ac6e82d59
  | 5, 12 => 0xeb3a5e75ea6e9317e9e7e9b0e9126fc1e8eb6e2be8dda73be8d70c52e8cda095e8bec0cfe7cd1d4ce79b8e1ae76b3ff8e75c394ae73bb1eae6d518cae5ff9c8de5a89531e5595532e50f0cb3e4f4ee82e4ca3f7be4c503c5e498c9f2e42ba5cae418bc2ae2fd802ce2c5d54be2acf12ae269a8a7e251ef48e1e2ea60e1c853a7e19beeebe1939ac3e15b87ebe12cc2f7e0d14c73e05cedc5e03bf201e030767bdfc61a70dfc1bc9adfc11f8cdf939ea9df3251a6df0e354cde94e35dde82fc94de709c6dddbb5f67dd7ac869dd3fcac1dd3dd77cdd10159ddcf59d4edcb754c9dc1aefd5dba20512da990548da8d3640da6a08b0da37c5fad9fe9065d9dca0db
  | 5, 13 => 0xfe9debf5fe2c5928fdcaa806fd9bec48fd853daefd22a917fd0735bcfc607c8afc4c89b5fc4a5846fbee68abfbe43a79fbbe5809fb9b670ffb9719c9fb4f2b26fa1a2295f972a0d2f8c1aeadf89a3d88f824c733f7c568d3f7b128d0f7a1aec9f790dc20f78f334af787a2bdf77e1f75f692c0f5f5d737e4f5a4e1d9f55fb409f541f79af51d0d96f4e3c551f46cc799f449c9a7f37bd3c9f34083b7f2e012a1f2d81e5df29b2d6ff2152df6f200e99ff1e5a6adf1daaaeef13c75a9f0a2a336f04836a3f04075a5ef6eefd0ef38c3a7eec46401eec2a8dbeebd6c7fee2781fbeda31964ed50beb7ed4d63bced4812d0ed096670ecc98d49ebd159f6eb7f95ee
  | 5, 14 => 0xffd9a27bff8dc7ffff899394ff5e970ffeeccf8dfee52013
  | 6, 0 => 0x6234faa05d7fbe905cf7b9a05aeca9305aec4e405a617bc0597f116053a0aa90522ed9a04f9236404f1fafb04f0f79c04dfaa2b04d29ea704d12aa604c70b1c04c3619d04b428e204a16832046ee7440451240d041b1dca03e5279703660c2b03534d9a032ef67e032c467d032b5a8a032807330307527402fecb0602f70aae02ed76e002e794d902e3c2c602dfb3fc02db17fb02d08b1d02b37dea027ee0ae026fbc42024e80740235b40c021e56b001e05d5b01e031f901dcfe4501ad8759019b9df0018e0023015ba2ee01545c0801188dab0107662100f3ed6a00ef1db800d828b500c2068600acbaaf0052249000490b610043ca73002d29bf0014844c
  | 6, 1 => 0xefd143c0ef5eb900ecbf3490ec701c70eae7aa50ea8cfd30e77a76c0e710e310e4cbd710e2434e50df2c1420dcf17140dc035d00d86f57d0d8687440d587b960d564c450d3da9250d359c730c7215fe0c67b73d0c5d10020c50f97e0c20e2a50c1e4a300c1d13100be6965e0bb523630b7d9fef0b686d570b4cc20b0b0cf3c10ae9ead70aa59cdc0a9a491e0a8b031c0a0d83b109d61b6709d4e64809adcf77098bd33b097bfd6f097a10e20955b13b0920d6f408e4487108ad0cab086bfb53086314b308588745084c4658082cce1307ebb60307e6e16007ddea3307bb735a0799e70807918cbb077b89e2074da44506ca069106ac076d066d96ee066a2e20
  | 6, 2 => 0x181066541810510217cf4e4417ccf99217604e3a171355041713290e16ca39331692916b163e50771625405d161c911f15e9c52315dcd70f1599245015962977156b0dce153dc90f152d620b151f4eb714f30e0214e9d16f144fd1d01429d4a71429105714230f8813c8107f13a179071375e3e3136e300f136ca930135539ae134f660f134c7eaa12fe6bc312de6ee912db94f212d374c712bfbe4112960a48126cdd0312671b7f1206649d1204124d11e714ca11dfd53011b9747711b8e276119fd243115fee2b1110d44011019857109c63841090c9bb106eae9b1044dce9101846891011bc3a0fe602630fdbb11c0fb9e32d0fb28dd10f7824a80f39fcf4
  | 6, 3 => 0x21f18c8121e938f621c81016216f93182147001c2123a0502116680321132b7d2107483b20d3e93f20a9d79d20a4103a203f27852011d0ca1fb94f361f842a621f6d95c01f6d249c1f624fe51f0b29291f065e311ee09f6b1edbb23d1eb73a191e8029321e6263691e5d01b71e0653991e018f851da9f2e71d8f4d471d76bbca1ca12c441ca02f3f1c3c1ab61c2e07621c1f75aa1bf88a1a1bf14cc31b9124b41b860a541b5c2a5f1b4113d91ab1720a1ab09f0b1a42e9981a2265e519f9a89c19f3e15b19e34c7319d66638198de0df197e3c21196ca7cb1960c9c8195402b8192136d719151d4818ea8a42189d3c401885be32186ea6d61846cf2b182be3b6
  | 6, 4 => 0x29b377462957bec0294f0d8929476e84293e95b128ef1ca328ee0e7e28eaa70a28c7895f2883bc1f2876fc5b283b1ea5283806b8282c328628299922280aa83b27ded55727c8929927bc4af6277f5c342764f6a5272689b52712221926faafec26f77ecd26f6c14f26da719e26c807e126b7d34d26b759a42684e51e2675287a26726afe266ce39f265272d5260c480025fe333525d36a0025cb8069259af0b5257c7548257c32f925774a402518503f25150c44250635c224f764a924ead05024c279ae245e5a8f2456ca7f242cadc0242c5cc223c5727923c46cf823b49037239676d523922ae1238adae02354420a2353258922dcf57722b51a102271aeee
  | 6, 5 => 0x3179467c312dbc00312b9fb8311f0db5311694be30f1ad1d30c8abd330b17a1b3096ea763095ee57307aa98e3066776b302d6057302774492fef10722fb233512f9651af2f66799d2f088e842e87cc942e768aba2e6d470c2e3e88b72e2f8b352e27d8602dff84c22df9a2a92def5d872daf179d2d95c1c52d8856e42d65fcbe2d142d472d0bc1d32cc90ca42cc1cb1c2cae4e702c9de2252c67cae02c2e4ab62c20d2b02c0d3aee2bcf42262bc4af6b2b9f679d2b9da3122b8c7cf42b686b952b26cf3a2add99d62ab853162aabfd042a8dfcfc2a75b07b2a754f702a6b32d62a66ec522a61de342a59aa5f2a26db172a21077829f8f1d529f6e7f229cddfad
  | 6, 6 => 0x38adb7f638602fc93816349b38043c9b3802f3bd37df9cee37c7466537709588376e43b537565b3237471223373b04383709bac936fdc91d36b3e9d536ac670536a6bde536a50a5a366e59d6364e50d1361dd21b35edbc0235d7ff9a35d5ae0035b69870357de6ed357bffb73570c484356b804f35221ef23517f283351336d63511303a350082eb34d330ee34ca23c934abd838346bcf4e3430330c340e9aaf340165d833f6482e33f1191433ea1cb133dba26633c524cc33ba4bfd3396d7d33389646d3347f434334605cb32f295cd32ce497732a9e996329f0fff3294827a327d991732742bc632716856320fc19631f7725031b2f5dd31abbd89317dfcb4
  | 6, 7 => 0x40cd19b440cd18b340c4a1b940b0706f4091e648408518af40826cee407b441c4079fc304037830f4003e0593f4f84493f4ba5ac3f1b4a183efbb24a3e9ef2753e7466ec3e4156613df392da3dcc51553dc52d9a3db683383dacb7323d6b37b73d59642e3d4e99eb3d07c2c43cf74d003ce53ae63cd392f63cc117773cb986ea3caec0a53c50d68e3c36e85d3c25dcbb3c0e21c23c0314193bfecf1e3bdc85da3bcac6343bc637f23bba216e3bb81bbb3b5697173b52f0a53b52b8be3b2586c63b0350da3a6287623a5cf8c93a57dadf39f0106c39c5e3d339900ff6398d7736393fa4c13932a5ca3916f76738ebeccd38e338d238d3089038cf0b7d38b9f3fe
  | 6, 8 => 0x480fe80c480fba054802432547db02ae47d878a647cd79ca47b4c88647aa713c47981afd478a49f3477cc5064769931347387634472f898a46e6f75946bf875546b35637468e10574687e83146833ab54665eb7c465e3cf4462c46d9462b078a4608574145d2f88b458d3b59455a5d6a453ee8754533bc484510eb1c44ffb57844f786d044e5e9ac44cfa88644cd9dbb449f1a56449036bd4464ae4f440f4caa440e576c440316cc43ecf03c43cfd02243bd795043b8f9c04384f20f43021124430194e442e75a8842beef9942b721db42a2194d429888974251a59241fe5aaf417cff7c4171400d412b7f81412980e441234dd541204cd840fca0bc40f80725
  | 6, 9 => 0x509446ac5094027a505c12075043fa5e502920de502287a3500e49854fec18bb4fd6ec914fcd3ae34f8f12914f851d854f553e644f24cbd84f13d1274eb4e2dd4ea771604e2f94c04e1ac1004db03bd74d785f4e4d5fac804d5c05044d1ce5b84d06ea164cc04d094ca522724c94a4814c8cb1db4c7bee924c7187b54c7057cf4c5bd5724c54b8914c27a1ce4c1a809e4bf2a9504be4d83f4b9bc5324b9b45b04afb94904af4b71b4aef32444ad2de604ac5524f4a4a14c649f7779749cd812849ac6b2e49ac29df4984a7ee49218e6248e58c7a48e27ff648d2f39748cd737f48c58d49489696794887b71b485ba1b9484685b94839ccfd4832068048228247
  | 6, 10 => 0x59ed538f59da68e659d65c29597c87b3596a8bd75967731d59600fe259495d91593c4ca659272eb7592346fb58fa58f358dc0f2158584493582a1dfa57ee2cd457e1921f57a73e5157955a765792c112573d5402573b1bad56e1541f56ad0f9756795940565fe93f5656a74b564852af55bce2b155b6de9e55b4101f55646e9354f8604f54e51637547ccefa543154da542b1e7d542728835404f86254026785539584b2533388af532cafce5302a98252f87a3952dc9e0252da336252ce738552ab3d2a52461d6752405743523aa4e65218db4b5218760c51f8409251f5f45a51d7f12451cb0199511f926c511aacd450fa3ba750e18d7450d82ae850c0d8b5
  | 6, 11 => 0x60e72b4b60e724a460e26e6c60c217b8608835a560834039607255606068ef8e6046db295fc161c85f89c68c5f6e839a5f4b5ede5f3c4d2a5f308bc85f1697c55f1318e45ef162035ec646835e914af75e7a13805e57abc85e4c0cad5e4abce15e3f2b7a5dd2d3085dcc1b195d97b4845d8bed585d89b7175d5885775d3d5f015d3949235d33c0b25d30003c5cf784c65ccf11255c9492b95c8ceb165c85798a5c8088085c7daf2d5c75c4525c6417d15c0718fa5bba12de5b9afd485b94c5e55b8c2d415b70bbbf5b3a98a85b39d7285b25d0c75b088f8d5af083df5aebce175ad340fa5ac80da45ac4fef15a7d00335a32730b5a2e92c75a1524f45a02a5be
  | 6, 12 => 0x689b9669687fec1d6870cb6e68511d88683dfc5e680e252c67e9093267c317b66781ad7c677ab25d676d648b675593d46739d8bf67159fdf670d3b8a66fac24766cf092c66ca9a8b66a42c2866898e75665c4b69665a17896638e2a66630224065fbe14b65a068736586fa0b656786c1655e77526557a6bb653de9c065107faa6505b0d6645547f56430b9b46421896063eab62763d0e295638c67d863838e06637f26a4635f1c2c635485296344ca566339e43b632659fa62eeaec462cf028762ac944362a5ea83629867ae62449e1d6241dbd862394a5f62377167620837ef61e2969861da9046617f55276157df4f6140db5e613d4b726138633c6114e579
  | 6, 13 => 0x6fd815fa6fcbf8df6fba15f26fb983f16fa4a6f36fa2f7f66fa0aaff6f6908b16f4b73666f41675a6f32ec426f2e53366ef5177f6eed11cf6ed1d0616e9066276e89a2ed6e63d98e6e4f1f596e0bc81a6dfad7ab6ddd51b86d4305816d4158f16d3f52d56d36c1316d3211626d15df226ce054836caf1c206c7559d66c53c0ff6c52f6bc6c26c8e26c01834d6bd2fe7c6bb45e216b8f04ab6b6af4a76b6986e86b5c9afc6b0938326af9a22e6af96ed26ade66bb6ad77b566abbd0076a6858b86a4469356a0b6cb76a09ab2869e0fe6c6993022a69904ec969801680695c582b692e530b6905b9a268ff567b68e217c768d37a4868d1801e68c28fcb68a5c6d1
  | 6, 14 => 0x771663b1770893ca770142ed76e5ecf6769471ab767d9cf076710f96764025037634ae9576348aac762d82d276230282761dc613761a10a87612964f75f16646757d757c75717f317506d57c74d5d42374c3855a749ce438749a2b1d7471381374683c2e745643337451b83c743ef1f27438d07673837d07737cb5ab735ce48a73220ce17303987c72ff941472e10d7b729dbd56728de33f7271e9d2726545e3724767c9722046f47217f0dd720e3ba172085ad971f66c3571ce89ab71c56e3171c2254871a643a67199082d71885ed6714ffd167144acee710cc6b5710cabca70b98907706b10d670612f157055eda17046605870419b13702cb3ee6fe46c0c
  | 6, 15 => 0x7f0821657ed3d5407ec40b0a7ebe66547e98284b7e1c684d7e1099507e0ffb987df0429c7de5d1ce7dd629e97dccd9d57dca13657da32a567d2f0cb37d095e6f7cafdafe7ca9d2d67c9beb6f7c7012067c69c7ac7c44c2a97c26cd4d7c25d9057c16abe37bf2d3df7be962ce7bdaafa57b83a88e7b775d457b63ddbb7b543a0c7b50ab157af32ac97aa92b3c7aa5514b7a5ddf0b7a3c06507a26269279dc935a79be2ef379a3ef36799c9bea797e35ac794ae7d2793cf2837923013e791551cf78edcfde78b4fc51789800b8787044117865d5887824b9177819f8fb77d0808077c1625477b19f65779f4cbd7778e1f5775d986477306be87727e47a771b7e73
  | 6, 16 => 0x864e4a88862b61798629b2da862622ee8624201b861308c385fceef485d3f1b585c8ebb78598a3ea8589079f856c2742855a852e8553758285485939854558af852ab1cb850c35c884f689b784e5450084db928084bc87d18472a5d1846803a3844446ba8404ca90840431c4839706458396952182e29c2e82d3ab048285d19f82435b5282010a3d81fdbe3b81dc3af581bafcec81b7e8a181b5da46819e39cd816c97b6815b97a3815278878123186b80f5fcb680b7ae0d808d4710808890d88086be368083d4c480506be7803db4e48034faf3801055907ff34b5d7fe37b567fd2996e7f6fe9a57f5540ab7f437af27f3662d37f2729e57f176a437f11a923
  | 6, 17 => 0x8eb514698ea1fe958e953daa8e7e27fa8e6d38e08e62e49d8e442a108e36d0b88e2b32378e0d53158de30dcc8db3e4d18db0cf368d9e26f28d87baaf8d846de58d73487f8d7040908d506b208cff243b8c9370cc8c864e638c810a2e8c693dd98c612b338c395f2e8c20befa8bfa44248bf613068bc686338b64b3d28b4fc6fd8b4d7dff8b37d24d8ad6c30a8aa661848a55ef648a4cabb68a308a028a223cab89b8555f89b078a2899850d4897d8a3a89567b7f8948682b892a1c168912eae388e0c07888d605128844c93b881d0412881b1446881161208803b91887c21ec787974983879345ea873cb3de8722b877871d603e86fe7b5786bd2ecb86a9da3c
  | 6, 18 => 0x96e3da4d96df43b196d32c7196ba1ae2969c0637968d889b9683adad9682d4149666643096477bff9645c25295c62b9c95b99ab995a576a9958677249540f393951e9d5094fa6d0294c29d7c947e37f49473577a945e9df8945e96cc9445fd69943c7228940dfbea93e268aa93c29c8f93c0f0c293bdc7ec93b947b093b92c6d9398bc5b9377ddb59366904493517b0192da151a92b4001992aba06092a30c2b927cc259922f6d0d922c12d49203ff0791ffae5391adc60d91a2724f9185b11f91846e179155d80d90d81d7090cfe49d90c1280190add563909a48299096aed2904f0b9a900b2bd38ff71b558fd948b28f9b5e7e8f5381e68ee14b3b8eb8e211
  | 6, 19 => 0xa1025bcca0d4b4f2a06867afa02bc727a027c249a026b85ca01255e9a009c0499fdb34c69fa7a67b9f7721049f68776e9f57b5359f51e0329f49470e9f413dea9f2365369ebeb7ab9e944c4a9e3091559e0f4baf9e0059f19db6bbbc9d80d8349d4679a89d44719a9ce7bacc9ce633969cc89da09c6e691e9c6ab3099c4376ad9c2516eb9bde81c69bbce8ef9b586de49b1d86119b1326969adefb8d9ad38dd19ad1553a9a9e12629a9834059a7314b89a68368a9a2c3bef9a064bff99e46bb999e228bc99c482b399b2202f99a54c6d99a2b309997a8b509911e93598803aaa986fdb369848fc8a98330e6797f7c93197f3a38e97a900d4977c3efd976da51b
  | 6, 20 => 0xa8f26535a8ebf4fea8c1a812a8b41e1fa8a2e638a8808eb5a86589f0a82a7f4ca80c056ca7a92333a7a51b79a796ec02a7680b40a7417cd9a71ac755a6e82702a6adf613a6abaf65a6885896a684a663a64115c7a6321de1a619bc05a5e6c4e0a5cac7e7a5c69417a59c8f4aa5825c07a57bbe3fa55b221fa55522ada554bc4da5268c60a50bb94aa4def47ea4c57467a482e82da447635ea442b0bba43f31daa432df81a425ea63a4200a69a41829e6a403530da3ea823da3bf6b23a3a634d0a3617b5ba324d770a3145eb7a2f26063a2cba19aa2b73283a29fa42ea298279ca23f937ba23f4553a172db3aa156e018a146f098a141e2b0a132f574a11ab7f3
  | 6, 21 => 0xb16a322db1513407b12424dcb0e465b4b0dab078b0d4cfb0b0bba077b0a21540b086467eb0594954b04ef62fb03b1c5fb025bb24b01825f9afe33fe5afc83905afb08738af801a3eaf6d5d61af6c85a2af39c502af30bdb6af1b4e50aefbd889aee22eefae8ba0d6ae76c3ebae70fc07ae41bbe6adf86844addc7fadadd1dfc7adce90e5adba6810ad9ef6a2ad9e4538ad85903dad55dfdfad4ef9bead4346c1ad0c5246acffb3b7acea1209acd98092ac63db58ac5c8f50ac25df0eabe50664abe006baabd1be50ab24d93caa939139aa787644aa73c4f7aa63da60aa0da5f8a9fcb6e2a9ce1c7ca9c5e3a9a99685cca97d5682a94ee9dea94e4c26a9378524
  | 6, 22 => 0xb9b1eac5b9908e18b938120cb93782d5b92ed4e5b91134e4b8f5deedb8ef0ac3b8b90937b8adc130b86910c1b8683981b8447ca3b83a527db80f6b91b7b44e17b7a2dfb8b73f5221b73473cfb727d032b71fafa1b6fde274b6f0bf6db6918e54b653dac5b64ff2b7b639e141b6326f95b58d480bb54c6749b52894d7b5138a73b5078931b501cbdab4f3c9b8b4adaf4db4aa69e1b49521a7b464d06fb4458a1bb4236344b4092f4fb4031912b3fc02f3b3ed5b8bb3a87120b37cbc67b3751e02b31cb8acb3056b52b2f057a8b2e8c230b2d19678b2b393d9b2a4b9a4b271210cb241402db22eee81b2295961b21bb57eb219bac1b2027060b1bf1783b1b09cf6
  | 6, 23 => 0xc0ea8fdec0bcaa41c0ad35bec074338fc0601ec0c05fca4bc0501ab2c0414560c03b8692c0390c8dc0289d89c01fed8fbfcdcf12bfa511b0bf1dd08fbef4698abeef04d4beae30fcbe8003fdbe75f68bbe50dd89be4b7193be283f30bdffe699bdeaa19cbde15cb9bdd660d0bd9e8579bd939a85bd90e3a2bd8df3c0bd15572dbcec169bbce0c2ddbcdc706fbcb0d08fbc9355e2bc6f9f2dbc6dd102bc5c84debc4bf847bc43eb7bbc43292ebc427ca7bc41eaa6bc2b96bcbc0fb82ebbc2772ebb63d5a0bb3d6029bb2543c6bb206e8ebadd42f4bab729cbbaaf0318baa98e72baa0fa3dba4b9584ba398c3dba2d782dba1bbcddba15a068ba01ed19b9e04f23
  | 6, 24 => 0xc8fdb65bc8e5d54bc8d9ebabc8d2a304c899405ac884ca36c87b1125c854a317c85437f1c80550b2c7ffc3fac7fd91bac7f90b15c7e5084ec7a1efdbc6f2313ac6e715e2c6d6cd0bc6cbd096c6bca5bdc6b4c81fc696e87cc67a9f67c663be5ac6418f80c63c5461c6216821c5cc702dc58efe9cc5754adfc56f016dc558aa30c54db304c5348a5fc4f297c5c4e9f229c4aef698c4543d00c4198cefc3ffee36c3ee7cd8c3ce7605c389fc62c37c89adc336fbbdc32cb8fdc32a18b2c3283e05c2e9316dc2e105a5c2d0a69bc2cfb834c28a8337c27102cac26eaddcc2621564c24c18d4c22a2a01c18feef9c119b904c11659d7c0f4f464c0eed90fc0ed9607
  | 6, 25 => 0xd125156ed119c088d0f39d96d0e9e310d0d69c04d0d0a6dad0ba0ecdd0b7e0f6d0b1f08cd0a6c8a1d09f833bd08d3145d0304f8ed00ebb89cff56f1fcff51fcecfd5c706cfc3d6c8cf945fdccf8fe04ccf3db218cef3c0f9cecbc4aece8455c7ce57ac3bce1ff6bdce12a4a5cdf952bdcdf7051bcde98c26cda5a127cda23031cd847587cd7d2113cd2f9a87cd02660dcd006770ccc1c65dccbd7e27cc8d5b81cc53376ecc50e2bccc28a731cbb9cbbacbb111c9cba58cc2cb666d76cb5b9707cb56b0ddcb3c4734cb35a6becafd8fb7cad2adadcab52095ca89fa32ca7f8e78ca4b28b2ca3a7d2aca384ebec9dc3ca8c9c9d29ac9a337e1c9335a3cc92179c3
  | 6, 26 => 0xd855b449d84aa2d4d813cf9bd7e9b6a5d7e554afd7e16a74d7752d5cd760dea1d7286011d708d53cd6d28f73d6c994d5d6c533cdd67575abd5b5f732d59c710cd56ebe0bd523344bd518c0d7d50ca86cd507e7e5d4d69456d4bf431cd4a17c39d46ff49dd44095a4d4374c0ad42f20f6d423cd20d4111eb8d40f201bd3e4b005d3ce1778d3c5ce8ed3bdb804d3b26446d3b1660cd38f1253d3893259d388640fd37e6ce9d3747852d35f9b67d359a53cd322c74ed30f5cc0d28ee49cd28b8426d28a3cc3d27a922dd2785b35d273d655d272a173d257e6b1d2352380d22b0b99d226d2ced1b24db5d177db43d1533549d150719dd1501b62d14cd7f0d12d9695
  | 6, 27 => 0xe0812815e07cda73e0774553e0401c68e03f3f8ce037bf84e0332e54e0311a7ee02a9d1bdfce3bacdfc61a70dfb81e1fdfa49964df3251a6df289c6ade99e5a6de674c6fde2d1464de1624f7ddfed331ddee73bdddd2f6b3ddccdae6ddc27edbdd85719fdd7c833cdd708b20dd580b4fdd4cdc90dd248bf7dcc4afdddcbf07cfdca857f3dc4bfb73dbff4567dbf9f105dbec312adbc96ae6dbc54258dbaac6f0dba3cbd1db9c940ddb8b1b57db730c14db2c04c2dafbb264da9c3286da75bf93da6bbe58da22ab4bda1e156bd9ea0449d9defb73d998f56ed9872263d9800c74d960fdc0d8f3cc44d8ef5f55d8dab3a9d8d89fe2d8b11e74d8a0ad14d878a468
  | 6, 28 => 0xe7767ef7e74e08bce6fce4bbe6c2b4a3e6b6fcb3e683b507e680d384e6670a64e6621bc7e6615d31e6603458e64fa4a7e633e38be6134504e60866ade601e5dee5fab644e5df4acbe5cf5d1ae5c43a1be5b59f31e5b14f72e59a4bdce58262d5e5636aa6e55b0a01e537b483e5370db4e4fe92b8e4db9391e4c840dee48c2845e45cf1a8e43ee8f9e42afbbae3e31dc2e3dddca9e3c51360e3c1f588e36fba64e36c4102e3699b66e303b513e2e5e457e2a8b53fe26f1c67e263d96ee2502f6ee24999c2e21cbbc9e2181d0de20a6b0fe20061ede1981671e1512fe1e12cc2f7e0f129dce0d14c73e0af1e99e0addab3e0ac164ae095db0ee0939b5be09352fc
  | 6, 29 => 0xef1c443def02ebd2eef93b79eee281b9eecc4b21ee8c9d8aee8c85c5ee86f87fee686940ee4c63e2ee1f5633ee039db0ee030bafeddf1e7bedbb5c29edb68ef4ecd212dceccb78d7ec98fe44ec93924eec86dce7ec638618ec4dd28bebf47eb2ebec6aeaebda0f09ebd7c85beba5f569eb9e1ad9eb85d71feb742755eb528e7eeb30502feaf8a3deeaed7e51ead3cc0beab83fdfea8223e1ea80d222ea57d8e9ea4f7863ea3bf558e9f7a1d8e9d50f06e9b4bd74e9816252e965554de8dda73be8b1e076e880da64e863d1a2e84e08c4e84caadee8213391e81ac0fde816e920e8111581e7fb885fe7c27976e7abcbdfe7aa2e0ee7aa2d14e78bb036e785fdfe
  | 6, 30 => 0xf5e25343f5ce2e36f5ac04d5f578cdb8f562a974f55cc843f5488ae3f541fa7ff51bb277f51a8d36f5065618f4f8b427f4edd726f4e372dbf4cd1427f47cad5df463f700f414e2eaf400c31ef3d72ddbf3c80da3f39f67a8f38a8398f35df7aff34083b7f33416d3f32d2f82f310bf4bf309a993f2e68106f2e42216f2cb926ef2c53f8bf2c33ef7f2614729f24a5a18f21902a6f2151d99f20f2668f1fc36fcf1f5f349f1da2abaf1ad4013f1995690f17aa4eff12f1cd8f12e8d47f11e928df0e3c35df0aee622f0a59231f0a2a336f087d020f070b8c4f051adddf036f21ef0127842eff605fcefda8041efa20139ef9d32cbef958234ef5eebb5ef5b6389
  | 6, 31 => 0xfc7977c1fc6de2affc607c8afc56c74efc51f3f7fc50e686fc4a5846fc3c8cf2fc36f5d5fc2cd28cfc26a617fc036149fbe56d04fbd087c6fbbda74afbbc5f5efbb44e4efb8b6608fb730ce7fb6a95a4fb4f2b26fb4b5219fb451315fb444fdbfb0f9e05face30dafab39c83fa9eceaefa1c4ed8f9f32222f9f2dac1f9de4694f9d0c3b2f9c0e503f9839ea2f9664f9bf95e616ff94f315af92d7118f91a5c0ef907646bf8ed5aa6f8e6a1cdf8d1f6b5f8aa28b6f89d714df89a3d88f7f8f3ecf7f123d3f7ee26ddf7d3b518f7c7b91ff79d3a02f7857e0ef7500c0df71bbd2ef711bdd1f6b94c07f6b06ce4f6aae868f69dc5fff69881caf6503dd2f600e8a6
  | 6, 32 => 0xffe652c7ff5e970ffeffdc7efefa7a99fedbee4efed79208fec782e7feb80fc2fe7526b8fe3f7c1ffe1f45d0fe1a5ce0fdf4a2a0fde1bf6ffdab0557fda57037fd9cc626fd26e3a2fd22e36ffd1a7fa3fd0b5821fcf10beefce64903fcb0ec34
  | 7, 0 => 0xa200d4a0a160b1f098a34cd094b711c0942af2908c04d1d08ae6dda08a8fb0e085a32270812e9d208028ac807a09209078c5152073f358006a947f1068d4b1306487f4b0644efc80626d8910620bd3c05ee8e6e05df19eb05d2cb9505b2eac505a617bc059202ed0573298d05717a68056af0ba056a8d1504ead27004dab5b30449e9850429783903b1e82a03acc1d503a7dab80371cc9a0331cac6031c85c902c57eb202c3490602c2c7cf020c607101dce98501be086c019fb52f019f51af019cb25a019bb823019520ef017ddc7401271ba70121f5f801189fc600ed4d6700af5a5c0095b9cd0074f4b800597d33002dcda3001c45a10012b9ad00053ce1
  | 7, 1 => 0x12a6e1471288b046128628ed124e515411ef6254119e0f60118950971182c6e9117f50641168bc00115a8b5e113fcc38112ec5f5111adfc21092866c106e2b611061bfb4103915950fe6c67b0fcf05c80fa21c940fa1b6220f8fbf640f7d0cdf0ed51c0e0ed4b88e0eced4e00eca39f90ec701c70ebbd2610e69f5e10e4d92b90e481d260e1bbdcb0e0b5f300db766cd0db6ae630daeef0b0d8687440d8050e70d3734df0d2f75e70d16ec7b0cfdf2310ce092220cbe8bee0c7d955a0c3025590c10da480c0600430bc301720bac83940b98289c0b8fd7500b7770420b6da8760b6d9ddb0b3c55ed0acc9fe20abcadba0aa0e59a0a8ec6ec0a61674a0a5db90d
  | 7, 2 => 0x1c92c2ce1c3126851bffa0d81bae7fb41b5236211ae8bcff1ae210281aa0a2381a5d2a9c1a3affb91a39cc121a2448241a0fd8341a08788319f1274919d36066199c0d93198b881a1972931919693037196105231916943218f7b2bb18b7166918a0914818917f941885be32184e84e3182077a417c0c8c917bee38a17bd685317bc20f017a485a0179fef4b176707ad1758b6fb1747ce4016a9bf7016a0d74d167ebc1d162eebfc1609134215e9c52315e8c12715e3d4b915d2e19715b94a3b156233bb15522f7014c6440914c1c4791425a5261419704e1405094413fda8db13fda56313b639f4138b29e31383c53113334a101301310912d4145e12d1ba1d
  | 7, 3 => 0x25a8f36925a35e4925a2fee7257200952565128124f897d824e43715245e6a9c245dbecd2454b560244ed4982422aaa323efb9852399309c237b121b23423ded232fdfb72329f3e22305e8be2304dae022f4630822b18a9522ab359622368c3a22203fbf22042a5f21f0ebfc21f0c8d321da3c2021ce133e2161cccc214b5c5a2132c46a212bd53221184a20210a352720fb4f1320f7268520d6dfe620cfe4c720814bc4202d96911ff8840e1fce16b31f548f781f3e23d61f2f304f1f18b6a31ecad99b1ec8714f1eb906901e85d81f1e25b0711e0c97d61df400891dce567e1daf8ff81daa88951d76bbca1d3fe8911d2535041d134ea11cfe81b51ca71189
  | 7, 4 => 0x316df46d3153dc70312262403105669a3062345c30567557303247ff302a880b302943dd2fe9a4152fb4080e2fa75c792f89bd162f2d333f2f14219e2ee6a1a12e400bc22db8ca292da8ca7c2d9c39b42d48cd4d2d1e130f2cf45da32ce18de02cddb00c2cdc123b2cdc11412cb216f42ca863242c2419fa2bf8498c2be315a92bd49bf52b93415e2b50353b2b4529312b33ca0b2b1d911c2afb76102af61e482ae3339f2a9ff2af2a3e9862298b941c28c54331289b7f93289b69732898a3ce28708577281e7a94280835bf27bf8f0327a10094273c4f3c2737ee7f26c7434a26c0eef9263c9d4626230e0926099ed525c7bf3b25c57f8825c5372925b30c42
  | 7, 5 => 0x3d4d45463d2f0dfc3d1d3cc93cf4fcd73cb7623b3c4e2a8a3c4da15b3c43a1fe3bfecf1e3b22fa393b1437703aea91fe3a7a6f103a75749a3a2a98543a1fbb5339ec6b7c39ddc34239ae918a3977cb6c3946c7173906ae8c38f9f1d038de45a83872f208386c9cad38610513382685c937fd769b37f723b837410a95374100aa37220c3f36eda4e236e920d736df2440368fcf5e36607174364aab833622fc1e3611835c35e0ca4f35d7765e35ac22d83572de9c354754af3545db6c350e8d4334c083293490cfe234485d333434cfff3407a96333c1281c33b3117533513a60334dadeb3344a17a331102a832e8732131cae27131c5767b31956a453179eb81
  | 7, 6 => 0x4815a6f34813484e48026f4a47e5621747e40a194798a982478064a1474faf68473bc88d4721d25b471241884709173b46e5e85746da15bd46d9a04f463c2547462101e5460441ab45de9edc45d63c98458408bd457aef8e456e319c4559b20f44f3bbc1447f5f9c445b6c6044462812443def3f442c5ec6442bf57443e9f3ef43b9406b43a70ae54371604c436627984313a39c4258c7cf424c63d0423d3c4e4222f01b41eeb52841be98b94199fba54183d8244158eb8241588a444117513140e8785440e6327b40bd4a3540a1669c407d3646400015073fcae7a43f68c2f93efbbcfe3ef2c9303eecfcd43ee4afcd3eafb7983e3acd793e3948983d73bda2
  | 7, 7 => 0x54dd2c84546c569f5442b9e753e05ed253a98b995394c2fe532862f053272c7c52f219fd52b8d9aa5264707e521c2316520b52db51ba44bf519e2ef4514cfb9b50d9d7ac50c5ab7250af841c508168075055c56e50390cb74fb750c94fa9bb174f6674a34f3f67de4ebdb7684eabf50f4e68e09d4e162c9e4df6d1214d8b61dc4d6207e44d4271424d1a63024d17cef94d12fa564ced57874c7f88724c02746c4bfbeabe4bddeb9a4b9c124d4b4480574afc9a304adae3894abb17904a7837724a654cc94a23df284a22dbc949ef7a9349c6e5c149a0cb714983083a4923b5654897f0584860daab485e935b485e2aaa485d3eb74830af3348304bb34828eedb
  | 7, 8 => 0x5ebfc50c5eb0a15f5eaa55175e6d15f35e531b045e4ae7d05dfc82eb5df995b15db7a25f5d42352f5d0c7e285cfb673a5c8704475c4539315bc475985b94c5e55b7a100e5b7034a45b4b75605aef23a75ac80da45a9cf1fb5a5f46385a3cffa55a2b544f5a24f22f59d8d2e5597beac6595af48458f9f4ac58d35d3458a7c81058a0143c58871ddb587897a0585ca8f858304ff0580558f457dde31c57c4bca2578e7901578a7e9757647e195735f67a571af9ba571a96485718f8f7570bee2656f51c3656d3c25556d1b67056ac9100569e151f569cb51f567266be563ced3656337c8455cb15de55784b9c555b33fd555672e15543a06755121b59550d9549
  | 7, 9 => 0x6b9b9cb66b7e8bcb6b5fb8f76b3017626aff82f66afd64966accd4e26ac996826ac4e77d6aa92e6d6a79e8db6a38ec4f6a1cb47d69f45ddb69dc4ea969bc6b266994ecb069904ec9697aed8e6903905d68e6746468e1164068c40f0e68c28fcb68b98d3a689eda76688509b668805b00683ecf34681623f0677bb7ae66f4290c6678e44966484c30663f447365d5f46765b7168f657bce9e64eb336364e12716649f79ed649434126438425e63fc3b3a632a33a462adb27b62a89ff761dae0f9616dfee3616cc25e615159d760c3ea8160bd3daa60b7ee81608f820d60821c3b603df357601c821e6000e1cf5fdd8b005f1ffa515f1829d45f0b51575f084a65
  | 7, 10 => 0x75072af274e4177e74929293748fae73743a72b173a86ee7739f2b3973964a89738b1b16732c6ab3732b86d6732141b472c7a5f272ba3b117266674e723d05cf7206a13071fe46de71faf0d171e4012d71d3a0287199af0d7152b6dd7101265370f6939870ddc82b70d14bca70cf873f70be61217094848b7032d0ab700f7e03700515106fa7339d6f9d17036f93c2616f58bf446ee55b736ed546436ebd895b6e8c9f706e89a2ed6e73d1506e5cbb9b6e5679f36e2e0e396df9a8166db9a0266d60d6bf6d584b7c6cfda38a6cee2f236cdc10756c96dad26c6d509b6c586de26c4406466c26c8e26c1bcbd26bf9ec0e6be9b77a6bc241a26bb6c94b6ba70ca7
  | 7, 11 => 0x8299ea11828b485b827a096a824b796981dad99b8168cc8a8147aab0813a3ab88130b34b8125afe681103ad380fcaa618084d4d2807d658080576af38050a21c802b88c97fec1ae67f89bf0c7f21f4997f1dbf9e7ef7c8007e151cff7e04ecbd7debd82b7ddb6c327ca027e27c6ce8657c3b9ef67c2fad4a7b4fb6487b09e3c77b07922d7aade3e47a5716df7a440b797a43146779fc07f679ef6f107923bfe778f708f978f2b9d878ec302a78bb489a7879d8617863c7107860e63978222d6677d89bf077ccf05577cb28f577c666a777af7d4477a60ff377a34c837796609e76a55f72768d3e1e75c3036c75b3979a75985b98755f4484755958767520f49f
  | 7, 12 => 0x8f295bc48f1e6cbd8f0b299c8e032ec18db99b488dabfb228d9225708d90b5ed8d7869e68d0cc78a8ce6acb38c9199e18c67789c8c648f2a8bf16b828be6fe078bdf6f2d8bd60d088bb9ccd68bb9cc5e8b8a55ea8b5cebb78b33bd8c8b04dcb88acee9438a70cca28a65a0758a2bce6e8a0fc32e89c21aea89b6e44f8985ddab89403b998919093289148cd388e9924688e512b688b6d63c8869664f8833f55187ca6cc4878c36e7878389bf8733d93087303edc86579877865599da863767db85fefde185c3ca7585b6fcdc85a6152685992def8569673c84ded761848ad928847b9d3f84611fef844d2e4583a64b19833e3f8282f86a4b82f711c782de9b5f
  | 7, 13 => 0x9bab3d6d9b5bb1f19b53791e9b1837b69ae8c2cb9a7aae439a2a447c9a13c89199cc77bd99c5d28899c2d0f499bb987e99864ce8996ff080996a983b995d02aa99344bb2993244bd990e95b2980e822f97fd6b5a976c8913974a5a3997220d509709d55196fce5c6965c95899651769995c62ad99575de8b955b050b95522fc394e9c25294c0f6be94b701b2948722919450e4ce9445b55492fb6e8992ecffdb92dc54cd929de9319248feae9238ce4391f2313691d7069f91b629f491a36be291869cbe915985fb914c64cb91248d7d911fadd990f7f1a090cda95f90cd29dd908d554b9078869d90269b4890211671901c386b9004c28d8f7bf8f38f4ddcde
  | 7, 14 => 0xa76b4f4da73450e5a7147ac5a70c7473a672bf8ba60e8762a5ee30aea5b52466a52cfac5a51b4ab5a4a7c0e8a49c6728a486a60aa4626ff5a442b0bba4234630a3bd8ff3a37df0daa360dc87a33be304a317fe4ba304b735a2facd73a2bb9b44a28a69a4a26f432ea23c3b8ba228926ea1f5268ba1b9040ca1b60c82a1a1dd48a138fd27a0d9da12a0ca5129a0be116ea0b148d7a06bbb55a057b4f4a040fd68a03a73baa022680ca017e70da00525279f6457389f196c859f0c24059f0681dc9e9aad359e99574a9e7b41be9e5912e49e552b289dfb72369d623e619d5c02279d1a45ca9cc1736c9caed7489c8e4b419c6f382f9c27b13a9c13384c9c0945a0
  | 7, 15 => 0xb3c24a54b3b71603b30f35e5b28f99edb247c34fb2466a4cb1e1004db158ad0fb146563db104e2a9b0c74a2eb08e7f29b03b1c5fb02b52ffafedb434afa8b472af3785adaeb1faadaea402e0ae8e3c58ae7a07f8ae603738ae313aa8ae055e75adf473f8add1dfc7adcd7a96adb1d04aad6daaecad6a1554ad54d30bad400959ad3bb472ad1aed5fad13ee5aacf4fbe3acb391a9acac968aac65f1b5ac4c1854ac47e169ac395480ac2ca674abd61055ab420daeaad24ca0aacdf93faab8de38aaaa4cddaa996aeeaa89c7d0aa83bfb1aa4263d7aa0315e7a999bcf9a9536d8da91c9a54a902c6c2a8efb302a894d850a88b3522a8583e27a7de7870a7ca4bdb
  | 7, 16 => 0xc0324461c0250ef6bfd73578bf8fc338bf6dea7dbef4c114beb019d9beae30fcbe54e56bbe30850abe0a6de4bdf5e118bdc419aebd569d44bd0264adbce81b84bcde1b51bc8f7c91bc61c990bc5c84debc53fd70bbc08aa1bba2f3c3bb732667bb5f66ffbaa98e72ba2d5b1fba01ed19b9cec865b9cc0f4ab99cd39fb9839c69b9825c29b970d61fb9238bb6b8b56134b88ec8b7b8261bbdb7d97460b7c28eabb7bf2eafb7a3cdffb749d50ab7401fceb6faa2a1b6f40975b699652cb67c160cb6403781b63e8ff7b59cf503b5784485b574d60cb5737f40b4fddd0cb4e39de7b4d28f2cb46a98ebb464d06fb4603763b45b0b1ab426fbacb403b48eb3f40118
  | 7, 17 => 0xcef414f6ceea398ccee27a34cec3fabece829475ce748121ce5c0043ce3f03d9ce12a4a5cd95c851cd4f93c0cd4ee83fcd43454dcd359d45ccf2d965ccc52a17ccc36279cc6e980bcc549ca4cc2eafb4cbd4e99acb5b9707cb2ed321caf504adcaca8817cab52095ca56cac1ca286de4ca17292dc9605a72c93615f1c930e386c8f98b0cc8c8ea72c72fa268c6d23a7ec69e7be3c6845cb4c654fc98c5b84604c5b4a9cec572457ac5155f83c4cf2a05c4755f1fc402ac9dc3ffee36c3f04a81c33fbb8bc33155b1c317b5fbc2feba38c2cf434cc23b429cc1a1f633c158b17ac157bd32c1489010c1181528c10c93d2c0f4f464c0b58cbbc0a94172c0828f42
  | 7, 18 => 0xdf38302cdf140ce9df0d723fded16563de49630fddedd987dd29ad5edd2587bbdcd8b66edca857f3dc63560edc194314dc15be7adbebff0fdbb4b841db79602cdafbdd83da50817dd98f9349d90e81a0d8efac19d8d69c0bd8a9c1e2d825c4b2d810e1e1d80bf947d7e5e446d7db0a89d75b8603d74112a8d72a81e3d6b7954cd687bc3ad622cee1d60a019dd601c8cad5f30c2ed53d1000d5124233d4de70c1d4cd42abd4bbee7cd466f399d3eac63ed3e6f896d3d3e2c2d394c8cad2e2b363d2d00b1fd2b65212d2824f4dd2310868d1c7e360d16ca0bed14cd7f0d14322b4d12c2851d1222bfcd11544c5d107be56d0aa0524d008a737d00843b7cf5420d8
  | 7, 19 => 0xf21bf636f195bf85f0dc50e3efced98def9fddedef95be8def8ada75ef8ac061ef3f8a25ef2e9b0fef24de20ef0000a9eef7c7d6eec0b2b9ede6024ced569842ed3de999ecc8d02fecbcb3e7ec99ef6debe50680ebba3cc3eb4ba032eabf3cfdeab44034eaa90edaea8d064cea8706daea3d9d77e98bdcbde964c3aee96017c9e94442dce935373ae91c666ae8eb8419e81e7959e7cbbd24e7c27976e673c6dde63dd93ee6343ff9e5df72f8e59a4bdce5589c89e50d18f3e4a63fcce49a5b9be47b2b3be3c06540e2acf12ae2a759d3e28a04cae2785dd5e2199ef9e1fa81cde1e47322e1722907e15d6829e08a5211e010dfbae00571fedfca1832dfb96348
  | 7, 20 => 0xfffb5f99ffe342c1ffab2b43ff7d79b1ff6b706aff6b3dfeff4da10aff478495ff33d146ff123350fe69f639fdeaed64fddfa55dfd414fbefc9b4eb0fc71364efc59b45ffc4e8f25fa78803ffa68ef68fa33b007f9f21ac6f9554771f91f3fb8f8d48a16f8a4b6b3f871c543f8571115f81aa65df8037aa5f75b3d8ef6f0fbb0f6e28123f698fa45f639ae76f61649e1f60c94a5f603f30ff5ed84a4f57b0f25f54a0a26f4fa1d32f49f418ef49e69cff42dbcb6f3b7b9ccf3a8a818f3a2e034f32a4c71f303c3f4f2d93631f2d02965f287c40cf280ddebf2646f6df2386b3c
  | 8, 0 => 0x1c02e4e51b54b30e1ae554351a52295d1a44266019edd2a919e4b47717c2485d168319a4167ebc1d167506e1155b07071444561113b478a2133606d912fd05a512c7ac7e128177ed126f593f126ac74e11f546a6116093e1111d5c611106cdc710af57191026e8da0f88aeee0f52f7e70ecd7e060e62c7b30e532e160e50224f0d359d660d2e3d660ce9f5680c9500f20c041eab0b203b970b15b6280af1fed60ae68dfb09efeca509d69a7109aaf7d808bba70d08719fb8080127790790ca2a0626d8910499b2c10451cc9a0426a54103e572760346c6ec0327c54502f5fddb02c7e1c6020fff7e01c0cf2f0193adbd0185e19d011dc73700f26ece002f4827
  | 8, 1 => 0x3da141243d9f9c853d88f5423d41059b3d0bb5b13ce7d84a3c79d3023b6b92a33b300c053a9cdd1a392a1219380b1a5e376a4f6936209e15352b3a5934d1c21a34bca48e33c0c90033ac494933740dd13263f9b83116eaad30a6803d2ff1212a2f21b87a2ea7d59d2e7627092dbb214e2d7c3bfb2d6782ad2d505d862cfda1512cf45da32c9d909e2b5379482b3933972a136a1429ac839628f2496d27ded55727d93e0026b6092925e0085924c4815c24ba3ed6244d7067241a19e723fc0e4423937e8523318113220a9a9b2205790021f40ce021da3c20214b274120bd10b42085ba6f1fbe639e1f505e561e4065cd1da3c2791d42c60e1c7f660e1c1160c6
  | 8, 2 => 0x5f6ce3e65ebd6c475db7a25f59bf3e1358652e3d56cff38d56b13491564fc878564cc3ef5619d07f560409b255fdc57d55da718055c46a9955b00d5b5593a3e1555e780a5400b90d53fc1e2653e9ff7853ad13b6537f76e6533d435d5310cae852b235145287772751f0701b51529dc450c1bb7d509f8ca3506e3a1a505960925046c4424ef5be6c4dcff4e94d2e4be94c50a0f34be20cd84b550f714a1cb69d4a0c99e0497bcdb248a30f4847aec13b4749554c470ecdb246e757da46ce968746cd9c50465f78f8458b6160455fb1d04541e8484488eff6424b4c7341cd32dd412582f040f62fdf3fd89f2f3f9ad3953e0da1cd3e0800243dd0cfa93da3a970
  | 8, 3 => 0x8260f229824f20f6824ebd768130b34b8128f3f38077f7197fbb0c1d7f82a65d7f1e4fa97f09dc387dcefbd27d57e2b57c3a52057c1b05047b7c8fb07b4367897a7938dc7a51c304797a416078e4f5a278a93579779b444e76abcfae763d4dee76374ac775b7bbb0752fd4817515bd0b749f06a773793d247278be20724ff73c71e3fb21712a2db970e422b070821968706ffaba70227bd66ebd78496bf2d3266ad542766a314b0769904ec96986998d690b81846874221a685bd80f67e36ec267360e8c6722ad006716b47367108e52664a2e4d6608c4136601c8f4655be55d63ff7f4762a89ff76271ccbe61318505611f665760c081b76013f4556001d5a7
  | 8, 4 => 0xacab5189ab858806ab7128a0a99d0106a92e1f67a888922ba70cc526a5ef21d7a54e664ba549f6c7a50f6f2da3dc39449eadcef39c08a19f9bed4a379bea8a5f9bce994c9ba44aeb9b6ed1639a8d182a999e3acc97941ecf967edfc8960bbbd995f96264956af0e494dbd1b494213f909406f9df92e1305c92bd460992a935379244de8391ffdd07917f8e9790970119900cc7b68faa1b9f8f9730f68f87e3d58ef8c9ee8e5c135a8d452c7b8cb80d3c8ca877188c53b6888c0b847c8b9a7c8c8b3625d88b1d15ca8ac1d328895dd9a188f2ca4188c3fb85868acfaf861a5c8185b3ccb184fccbd184d0ab2d841693fa83b31a7d838f9fac836cb1a683490ab0
  | 8, 5 => 0xd982c8fbd80e38fad77ae2dbd45050ead43def69d4374292d3f99519d23eabb7d1c37e0ed118e234d111535ad0bc3a17ceb7c1d8ce1b7673ce16f6e3cd52d7cdcccd458fcb694c08cade8301cad7f953cacb121cca94fea2c9b6f21ec9ad816cc98e47ffc82a4e78c77d5d96c70cbdc8c66c1ee5c6579413c5af49adc51833dcc4ed5b06c3cfca56c09467eabfa320febf942fc8bf75efa6be769f18be2c3e52bd95ab3dbd541193bcfd0d22bcc844cbbbd7439fbb553d6fbaf4e799b9c192a0b7b7f427b5c668b8b536f93db535655eb3ef6d88b35ff266b25ec8e9b229bc80b19f34c8b158ad0fb0b06ff8b0316723afabcd08adf473f8ad70b361ad48081d
  | 8, 6 => 0xff597415ff33d146feceb7ccfbadfa39f98cef47f9201a0ef7af6be0f6b00b97f6726f33f4da989ff46969daf303c3f4f29f8f19f29bf981f26d989ff179c596efb5a3deeecba126edbd194fec663512eb406b8feb2014dbeb1c83bee9f6ba3be9b88a37e892c0b4e76e1fb8e44b50b2e4386609e3cc9162e1c02f6ee173acfedf0b1436def890b3de9c7c68da1ba67f
  | 9, 0 => 0xfe971ab2e5f2c308d43a869fc68acfd0c43bc065bc1d1430ba47a1388302b3d68061f0327d24fcc077cbd18269904ec95d017f514e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf195708110ee8d64b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc4300a6a0a804dd6210500900b92a6a9082a0172181414024020000000000007c865505039009324c02c82a01255052500e40200000a620a401480694941500a0a4002c40a017318141402402e42820b20a80595621053010093a6c02c82a012741a53505402e630282900805815354c415009b28292801201325885350540264b108281c805d463505009009bac429a82a017054c52105402e6282a420a8040000148414803826c29082a016058052105402000000b20a4000000000000004000020a05100000004140e200
  | 1 => 0x13288281480505624c102900b828280405201760c9058c8406e62820b20a805c02641641500b82c628282a012640e05905402aeb02a420a805956510502900b1ac620a012012741a52505402c6b188281480505324c8009009b26c02c82a0100105058c93026aa0a6a014805c036548415009baca20a012017648005881402ec20a0501c805c14140a03900b2aca20a072015354c52105402829920b190805cd415403250083cc428282a01605804140e4020000064a0a400c962105009008000000084882304c005905402
  | 2 => 0x409000b20a804c16210530100a986c02c82a01764c0058c1402e630282814804020694841500b98a0a8082a015340205905402eca080b20a80bd54154032500a9a0d29082a0162580535054020f318a0a0a805cc6550520500a0a6428064a01721050080e40282b006481c8054d0381641500a0a01014072015301a5350540200034a6a0a604154141403900baac420a642017018d4140e4024c8040b20a8041e6214d41500b18c428282a01079884140e402e01920b20a804c9264164150093282828072017014d05905402
  | 3 => 0xa40040b20a8040006941414c0b1ac420a0720130505324c040260b18a0a0a805d9430164350173a60a0a602017650535081402a6834a620a805c86350503900baac4a0a64a017054c05905402e0b1a828048058962105009008040702c82a01305053000a4024e8300b20a8055d300164150083a0d29a82a017654805905402648140b20a804d94149403900b02ca20a60a017558c414c0402e429a0b20a804dd6210503900ba8c6a0a052016558c414c0402ae0140b20a805cd6050503900b82c620a052010280e05905402
  | 4 => 0x82990401896214d41500bb06482c6420141581324c84020000000000001c86550530100a9a64a9882a0170195414c9402649900b20a805d93101631501532a682c82a017558841480402e0a9aa620a805050694032500b82c4a0a012015200e05905402e4282a020a804814148003900ab84c82c82a013258c505054026e9020b20a805410081641500bb28290207201075944140a402a0834a420a805c96314141500b1ac420a012016358c505054026e9320b20a80505650c900900a98c029a82a015040e05905402
  | 5 => 0xa4992a420a804995041641500a926ca9082a0137588505054026e834a0a0a805c86350500900992c428282a017558d4148140282b00648148054d0281641500b1ac428282a01375944140e402e4982a420a805816210500900b80c6a0a05201604c953105402e6312a0a0a8040000149414801326482c82a0150588535054024ca900b20a805816210503900b12c628282a01751814140e40240a0a649008040065105320c0a98c429a82a0175589414c0402eab028281c805415214041500b02c020a05201364d852105402
  | 6 => 0xce18282980804dd6510520500b82a4a9082a015040a05905402a4834a420a805d9414c900900a0a6002c60a017058841480402ea30282814805d56310520500b12c428282a01764c4058c5406e420aa0192805414154032500a9ac628282a01414c90080e402a0034a0a0a804c95201641500a90c029a82a01735894140e4026ea900b20a805c16510532100932829a80520172195414c14020c8300b20a804dd6210502900bb282982052013058d414c0402ea31282814805053209403900baac6a0a402016748141480402
  | 7 => 0xa6a900b20a805cd5054041500b82ca20a64a010000000000004eab0282990805d92101621501a9aa0a9882a01414d535081402a4a9aa420a8040036148414c0b82c620a60201574c1059054020aa0a0a0148054d6214141500b12c420a072017254d53105402eca0a0a81c804194141632500b90c0a0a072010080a05905402000000720a401d93254041500bb26402c64a037640a059054020f302a620a80481635052010093a0d28282a014159530481402e4b0282814804c96510502900b10ca20a052017018953505402
  | 8 => 0xe4a82a420a8055d6314141500b02c029a82a01414d92040e402e0a0a0101c805415201641500ba8c0a0a64a01764c8058c9402ec9920b20a8050532016325009bac0a9082a017254150105402a4a82a420a804dd6210532100b2ac420a4020172181535054028299201014805d84341643101792c6a0a05201724d952105402c6b2882814805c16310503900bb28298007201574c152105402829920501c805cd5254841500aba4082c82a016054153105402ae034a420a805cd4140203900b2ac420a64201504c950105402
  | 9 => 0x64b0282990805816214d41500bb28298005201414c9350814020f300a6a0a805d56050520500a0a6c9024020176505324c8402ae8300b20a805cd4140202900b92c0a9882a01574d952105402e6a0a0501c804c90081641500bb260a9082a01574c90590540264834a420a804d906948415009920702c82a015054d50105402eab0282982804c96350532100a904c02c82a017218d50505402c0b288281480505624c1301008000029a82900605053240240200300a420a6055d3601641500992c029a82a01001050500e302
  | 10 => 0x320b20a60400414c9038c08008299005181000d80590530200298a420a6040041494008c08008281407181001052040e3020020a6a014604004350c018c1400ca20a6098100105058c8302001b2a020a6040065105324c08006002c60981000814148030200282a020a6040032402028c0800c6a0a011810014105905302000040b20a6040006454048c14000c82c6498300195414803020031a828146040021016214c180060a0a601810000e059053020020a649906040041548304c0800c620a071810018c50505302
  | 11 => 0x140b20a60400610c9038c180064a90829810010532402302001000b20a60400610c9028c180040a0a01181000000000e100001b2a420a6040041402038c08006c8a8091828014d53105302001300b20a6040052016414c08006402c64981001805350530200102a420a60400414d5204c08008290205181000000010510000292a420a6040026416414c08004082c829810001a52105302003288281c6040041494038c0800caa0a64981001894140a302001b20b20a6040062141414c0800a482c829810018841402302
  | 12 => 0x310829806040020016204c08008298005181000c9058c83060020a6081c6040030016414c0800a602c8298100105350023020020a648146040006949414c0800c429a82981001814140a30200318829806040065105204c08006c90207181001053000e30200282a420a6040053416414c08004ca8082981000000000a10000300648146040031016314c18000301c0918280000414c92000020aa01926040062505324c0800c420a0718100181414c13020020a608146040015454048c1400ca20a01181001944140a302
  | 13 => 0x34a620a6040062105200c0800a0a9882981001400590530200000000000040065505320c08008282c609810018953105302003008281c6040060549414c0800caa0a07181000c8500c93020020a0a81c60400624c1300c08006098005181001815310530200182828046040063105008c08000aa0a05181000952500e302000300b20a6040065505300c08006482c8298100105504c8302001900b20a6040065505028c0800c099201181001884140a302001aa6a01460c0041402028c08006aa0a40181000000500e202
  | 14 => 0x3128281c6040030416414c0800828280518100181535053020031a8281c60400414c9200c08000c82c64981000154140e3020020a640046040025505300c08008628886982800590590d3050018a6202460a0062105320c08000a82805181001815210530200302829006040060505324c08008290005181001053200e3020020a4001c60400650c9008c08004aa0a071810018d50505302001aa828146040053548414c0800ca19203183001053540a3020020a0a8146040052140414c08004c82807181001804140a302
  | 15 => 0x20aa09926040052541414c08008299240981000191500e30600302828046040005414038c080082a080718280105524c1302003006481c6040060505038c0800c6a9282981000c15210530200312608146040065505204c08000002c64901000d53500a302001920b1906040041416204c0800829a8409810018c5250530200312828046040036494008c0800caa0a60981001895050530200318828146040053549414c0800649a8409810018d414c93020020a409906040036481200c08000101407181000c932002302
  | 16 => 0x22a8a01c60a0043416430c1400a0a8064981000c90080e3020029aa020a6040060505204c080082992609810018443412305001326a01460400314c4028c18006412807181000190590d3050031a829806040063505204c0800409924018100181324c830200190a219260c0016416324c180042908071830001a500c930200312a6a0a60400354d4048c14004090007181000c950105302000aa2a01c60a00304c9300c08008602c86982801052540e3020020a649806040063505200c08006c928071810014d50505302
  | 17 => 0x2a81c40a000000202880800001aa4090100000324c8202000000301c40a000010d43081400001920710100000324c82060000082900404000010502880800001a8409010000020480202000004299040c0000085210818000002c829010000025006206000000b18a40a0000105300808000020a40901000003540a20600000a0a0a40400001443248180064814071810018d414c1302003028299060400354d4204c08004a92807183000551500a306003288680c60a003254c414c08006402c649830018d414c8302
  | 18 => 0x301c40c0000115310814000020a071010000003812205000000501c40c000014831481800002928290100000500c920200000a221a40a00001140388140000208071028000041412205000000000000c00000c1300808000019201101000003500a20600000a420a40400000940388080000014071010000041504205000008202440a000005504881400001a8031028000035012205000004081c4040000141324808000019203103000004340620500000648144040000105324808000002c40901000003200e202
  | 19 => 0x6298840c00000c50488140000102641010000050105202000008600c40a00000c5038818000002c86102800000080e202000006001c40400000c1008808000002c609010000041402202000006a00c40c000000602881800001aa051010000001812205000008602440a0000105018814000020a609010000035485206000000a81440400000c8028818000019207103000003508520600000a6a0a404000009531081800001a8051010000020402202000006081c4040000105038814000020a64101000002540e206
  | 20 => 0x6201c40c00000c800880800001aa82102800003140e205000002a01c40c0000016320808000018a05103000000500a202000002a81c40c00000850288180000190051010000035002202000006a90040400000c002880800001aa09102800001540a206000004201c40c000008002880800000a807102800002100a206000004a0044040000095038808000018a031028000000000005000000a81c4040000080038808000018a6210280000314062060000040814404000014c414808000018809102800005150c205
  | 21 => 0xb21a40a00000c801881800001900710300000324c020200000649024040000115314814000029260901000002500e206000008682440a0000016414814000018805103000004540e2050000064900404000014132080800001aa421030000053105205000004280c40c00000c4038814000010a07103000001500a206000008601c40a000001621481800001820510100000058c5206000002a02440a0000148304808000019205103000004340e205000000b19240c000014532081800002280310280000254c0202
  | 22 => 0xc9102000000020a204000000043441400000008288280000000c8106000000018a20a000000021041800000000308300000000c510600000001002040000000300408000000042883000000000e106000000020820a000000043041400000006088100000000c410500000000042040000000310418000000005083000000000e105000000002420a00000000284080000000640810000000081102000000019220c000000003840800000000308280000324c1202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50100200c0200400
  | 5, 0 => 0x7c1e0741c06c1a0641805c160541404c12044100040303c0203803034060300b028090080801c06
  | 5, 1 => 0x3405c330b0320c4300bc2e0182d0b0210ac2a0a4010082809c06098250902305c22084210800e
  | 5, 2 => 0x124001201a11c4600045110250844305c42104210e4400fc060f83d0f03b00c3a0e4000e0370d835
  | 5, 3 => 0x16802028021641a16057018561540e15053148470005205c441445013c4e0184d130010084b0084a
  | 5, 4 => 0x1bc6e1b46c0086b1a8690186819c66000651900307c63188611801c17c5e17403170270285b0403a
  | 5, 5 => 0x1f85b1f47c1ec1604c7a0487913c7800c1b0100213c041dc071d81e12017018751d0731c8011c470
  | 5, 6 => 0x1f8330e021014032348c22c8a0d006224172203621c86214840e82f05c1320c820a08109c800947f
  | 5, 7 => 0x1fc8f0c42025005004120448e0904c24c061c43f24846084911100f000671941b2408f1bc0003c8e
  | 5, 8 => 0x290812082106c0628ca2164a1018a027c482789d2705a26c012685306c462649825c24258081b495
  | 5, 9 => 0x2b881128880b400018282b421180002b0682ac9f2a8a90183a194630e0a81d03b29c59184a62943b
  | 5, 10 => 0x2e4b800817164062dc022d8772d4b406c761481a2ccb205cb11900611cb0234020001f2bc6f00c01
  | 5, 11 => 0x84c40e86030c69308c1300bf06cbe084bd130692f0bb0e84128046274062e8500082125c0226859
  | 5, 12 => 0x334cc2c4cb13c130e43a008170208132838120811d0343240301cc831c173184d004491b432054c5
  | 5, 13 => 0x368033649705c0205cd83204d2dcd70c4d625047018d50941108420350d3348d1340b71b46533cce
  | 5, 14 => 0x2e8e32a0e2320030ece123c063807b294df37863250dd370db1dc1720ca01d81705c212741b2049a
  | 5, 15 => 0x3b0eb1302300001014ea2344014c030084c3a4e8084e539c713988806c01240e50e060008ab39000
  | 5, 16 => 0x3c8013c4063c098084bb3bc020185f3b8b100c81208210385900c8139c213b4e8254591fca110c53
  | 5, 17 => 0x3e8011dcf900cf8294003dc0126c881d0c83d83a05cf532cc3144ee2880f3d0f3040290e46800c06
  | 5, 18 => 0x5c5a34c16048ff06806084fe008cd018d73f4fc114fb0447110c02008000504304c672404028421
  | 5, 19 => 0x418cf0e45b034ca1d821144814142e0ad04018e1144ee2390331c000d402018be36d02404a501900
  | 5, 20 => 0x4491111c11440d917d0f05c02438020c4ba4350c42ce83950a01871424cf420020e89017c3841c64
  | 5, 21 => 0x3b40007063019190011830c02008ba0005034ca835d171ecdf459151011434c211ec9f335133b433
  | 5, 22 => 0x551f05c033a11e0d4004742e1c803070034711b06d1a004b71b0292200200421404b105c013c4a8
  | 5, 23 => 0x1fd261c0bb11c45064a52ec18448023a00305c1b08410005250192448d2219ce724029484394809f
  | 5, 24 => 0x3b00a3600900d0a40c864ad2a008cd4a4043d4454603a05d2040d2822051039160686049ca20085e
  | 5, 25 => 0x4c93112d304bc490fc82048d72f12e05043220210b8021904001c410512d16c3b0e8304b0d81702b
  | 5, 26 => 0x80646017268ee4dd364d467458350181a4813405c1f0a1233cc060cccf44852444ec008114cc97
  | 5, 27 => 0x3b01b4f42e4f0022208d2201b3cc024280e0e86c4ece506d3a0e53901800018600c9013280320d38
  | 5, 28 => 0x1993f184e84f8ed
  | 6, 0 => 0x559555515308400085525455053d4e0054d5314b529495200051cfc51945510fc001435081b50540
  | 6, 1 => 0x5881b5a9695149b5a16758d4f50d665956458d625856057d5e5755c56d5a009205515906c0056157
  | 6, 2 => 0x5e96c5b1745e57859d77599605d9655d56e2997400d725cc065c94b5c49f53d705bd6e5b56c5ac00
  | 6, 3 => 0x6256a6056c6200261d86615805018460d6c26d82605805b17f4956b12d4b5a97e26d7d5f1735b17b
  | 6, 4 => 0x5b18e481956500059c1764d92644015997200d4d640005fd595016a63d7f3d943638006358c62d8a
  | 6, 5 => 0x85a25c98506da1600a6598016819f26d9e6556c6759c66d856614166999661780c1970857665957
  | 6, 6 => 0x85b06bd60541ae5a97f6b5ac5d003659ab621aa5c9a955da869d8c69806641a56914500406655a3
  | 6, 7 => 0x5adb4585626cd7755003601715d02160003564025b16c60d8f5d9b258021655b06c58506c020194b
  | 6, 8 => 0x5db85fc015414450d6c085b76215f5802148d875b1b6085b56ad506100200c21501990016f601a0
  | 6, 9 => 0x5695e581c00858d5a8236d5956fdbe6f5bc5016a6ec1b515aa085875e57f651806e9a25b00350db9
  | 6, 10 => 0x719700c17048dc061dc55b1b07119860d6c6899a5a9c35a95c00c2165d765b000019575c1c27041b
  | 6, 11 => 0x511476d5816d56a005716a5ce7197c5b1cd731425058e61d6c72c0059574651ca5b1c9721c708402
  | 6, 12 => 0x6754773d66019d25895c6ddd1019d06496c5757206c21614025d14069d59515a26a1cf5897f5dd9f
  | 6, 13 => 0x7655f299525c80665421661745c5d8735d7541d25cdae681800c0175d9d6601d5001d474d635a567
  | 6, 14 => 0x5116c50ddf7787e7756a7756b12ddc085c9589a15b1db6e001675da58d6b1f9605dc015d82106db3
  | 6, 15 => 0x5b0030180206d5a56d6a5fdc705d4453db96c1e45b00626d7f6b56a78d405d974085e208578785e0
  | 6, 16 => 0x5556265403009207996808570531e152d9a004016156759de553c2106dad5c94d5c94c77dd15a963
  | 6, 17 => 0x5d123519ab5a0065b195511ea7a5705c8012b8025fd76005e80094b5a94379d50019c2481576c172
  | 6, 18 => 0x6a80200943009675989f5a95e6b5ed6b1975155f679ec589776300153c036fd9f001735641b7adb0
  | 6, 19 => 0x540025b00261d966a9ef639d27101b6897f0c09b614216c1de5cd6c73d7b7b920515c60096b5b803
  | 6, 20 => 0x7314064d7857980589d76ade4781f16e1767c04b0856f00959085585e98e508005696b5496c06c00
  | 6, 21 => 0x7794b0857659d50705a27d179685ec6c18d565727cc176f14066c010016c621807c98a5a8015e193
  | 6, 22 => 0x5e16c7e5955d1785c9812b9855300075df45ad447e1a612d7c08583085bc085f779da65b5f6571f5
  | 6, 23 => 0x6d19f5114b604026c147615f75d02176de1000035cda9589927b18f6bdf663159501fa7a55a72566
  | 6, 24 => 0x85777f976579fd5817006d9a009925a154595b0660025b148009535d1a7661a85e1fc5b9fb06d77
  | 6, 25 => 0x5d8025d168669507b958565cb5496000d805c9873f162762005ad4d084176fd450c1ff5a17b06d43
  | 6, 26 => 0x6917f06d6c601df53d705b1445117c7d1b55412557d7f0094f085bb5b1590041b085ef6756500003
  | 6, 27 => 0x5701b00e020194c71d6a5b17065c02085a65e5a2804025016c5c1dd085955b16a085e3009886e9db
  | 6, 28 => 0x5db0738217ad4180c021f98c52d7652d405c9b1509415540600daa61000009a258db0689875b16a
  | 6, 29 => 0xd60511e9511a655d62601f70095b5aa055017d00de700803709578117706d9973401655d658976
  | 6, 30 => 0x6bd7608402579ed299c07c98f6b99850db0775ec589ae6a5f75b1767096c6d56a65523084035a5f4
  | 6, 31 => 0x5b003085a253df26154b581b35ad8512d4b5c950701c612dee06c06001595b14f05d6e50d7b81968
  | 6, 32 => 0x7c1648116b57d74085805f14f568216018067d440856b12d476516281c9f729607bd87749627d9d0
  | 6, 33 => 0x821e95b9fb58d7056406669d600d9f5655c5a0025fd6a06d435818e5b006008035d96c06d6a00dbe
  | 6, 34 => 0x9685d97073c1b82c2100421829b07797261d9906d78615ed59c010020952d590015d019645ad6c
  | 6, 35 => 0x515a263006500016a821825b000df6085435cd765fc1b55dad83e0e835a2831435116c5c98105c4b
  | 6, 36 => 0x5c16659562569500196884172630065594854d5856d4550d9750d4a77c065a16c00c025796053db9
  | 6, 37 => 0x72d405cc1b005686c198771a17297d6b9ab00c21725747ed6c06e00019776549b5fd8559d7665580
  | 6, 38 => 0x571ba76d436016a0095d58002515d0634f665d4f7b6126c1bc502115d021601595d5765b5eb00d62
  | 6, 39 => 0x8215b18c4959005d9455dfa655c96880271d5c76c2152d956254f615a977406565786609b60940
  | 6, 40 => 0x51c016c16006d7405d7362194655a7811a86658561d7749544534065ed81510015e1805b14201970
  | 6, 41 => 0x59c2153dd8495aa84dbc70c1765430565535a9745a944001f456d4d50da6615b062d695018873192
  | 6, 42 => 0x5d14b77d6d7c9cd6cc0252df20016075d65085c67041b5dcfc851445b9a86894365d255498552d96
  | 6, 43 => 0x5901b57d7f5657f5696a06d84586155102160401001400015026d74019875b18e689836056c50401
  | 6, 44 => 0x861d66e1eb0196a85e16669706dc025b144601d06116c5c145565b578563781475656b67821009c7
  | 6, 45 => 0x4961a688235dd447a4065d95779d687dd62865b05c99052d5053dbf4956a005876b9c858d617a5b0
  | 6, 46 => 0x6c1b5fc038757f578037b5778700386d2362d60001db7b1627a54b5f4035a198009527102127da2
  | 6, 47 => 0x5f5ff5b16c5b1515a14353d976fd4b6f9636a5b05716c7b9cc7858b879a25b9685016250d505c951
  | 6, 48 => 0x3d96b65003601ba515ab019955b17c00c0259d7053d665656506dd00081b534a65d00287d6c5615b
  | 6, 49 => 0x5add079c215b0015d16c6a5576f1792b99b6156a57d62654218814450d7f5a5730096c76d8061dc2
  | 6, 50 => 0x6596b885857d940710035fd59001c663d84779bb5a166510025e0061f95c70d605a9d05a959655a7
  | 6, 51 => 0x857008421614215016c689720840361c215a0fc019f65d990555af009c3531a426d626997052db9
  | 6, 52 => 0x8520521537c994655405558e688035dd85514015656b8894c69d785d89b689eb06d6b6556c51148
  | 6, 53 => 0x7294b6a5aa5800070d6d086247ec215a964510fc50c1b88d6808587515435c98f06de3085607ed87
  | 6, 54 => 0x17d5cd5a5a6045f17f5ed6c06dd0825597616859d6658017019a266d81765cb5c8020082165821
  | 6, 55 => 0x5f18e5101b5a9b47b800765807a56174544511740057400c216e9a276c215fd406f98c53d4b52dcd
  | 6, 56 => 0x6e1955b16c009855a96f6dc1b64d805c0216c20b719b5019a25d147571770096c3da25009af56801
  | 6, 57 => 0x98c589b76656b89dbf5b1455b1d289a040099d5a8026659b06d7626d7d5c1f658d6851d4d5001b
  | 6, 58 => 0x5741b00160085986d5870080269802661a405d9506c02615687d9745fd575c1744802161da15014b
  | 6, 59 => 0x52c006c15c3d8065a1a959d775981b8a1cc019a27a18d5d9875fc0152c0205d6a511a45e18f6e9db
  | 6, 60 => 0x5cf5341706d62760175c9d0550215cc7e72d44741dd541c60180660406085630858f59df26cdfb
  | 6, 61 => 0x5656a0096005d780057d5b1d079d4575d6206c0058d90009fb5d87e085955315f2b8006554b6155a
  | 6, 62 => 0x6edde5fc216d5a62b96f5b1b06d1be7b0217c817511650196c58d5949543758215a9b47660957d7f
  | 6, 63 => 0x5ad725c9850057206d6706c037116c5416a5a97f084016996c5a800018068a4006914464c7e581c0
  | 6, 64 => 0x5016852ded0856208587569e3655747849f71985604005019d6e5a25ad68
  | 7, 0 => 0x90a389062c9023f8fa3d8f23b8d16c5b23a8e6388de368ca358d2338ca318c1788be2e8b62c8ae2a
  | 7, 1 => 0x9516c94e528de4d9465093e4e934fc9324b92a498ca4826e479189b8d24526c9b8f24490e305b22e
  | 7, 2 => 0x9a2675b2666325b26e429966498e628da619825f8e25e9763c9723696e2d8c56c96a599625795a55
  | 7, 3 => 0x8ee739ca4f9c56c9c24d8d82126e6f9b96c9b5bb9765b9b23e932568e26b9366a8ba4206c219a661
  | 7, 4 => 0x936408ae788fa7226e7a936319e49b5b23e93d6c9623c9e2779da4c5b0fc97e6b98a2b9b62b9d674
  | 7, 5 => 0xa0e378da8292a819763ca00213f2329fe5894a3c93e429f89b9f6586827c99e3e5b27b96e529218c
  | 7, 6 => 0xa328b8b667a2a518da37a264da228793a689c96c8fa7298e5ba18fca167fa10fc9d2428e09b8b26b
  | 7, 7 => 0x99e5da149b906579663197e5d8c63a9e09b9fd6c96e61a3e3e3f2369f2598ae5da3a7426d6c9368d
  | 7, 8 => 0x95e528de8aa4a59a0a639e2539c8219789b9e27a8fa6fa467f3f23e5b2588da593f2909da8b63251
  | 7, 9 => 0xa324a8fe42a56319709b99e31a52849627ba22948aa858c682996616822b3f258a4e743f29097682
  | 7, 10 => 0x93e4c9d29a8c686976998de988d2979fd6c9c296926879d1785b25390a4e8b65b9023e9e25863274
  | 7, 11 => 0xa422e976a2936a18f2a006e5f936676329f94a9e90a315e27f9de9d9e29c9822ba6e32a2d8c6ee3b
  | 7, 12 => 0x9f28b9f63b26d78a4a758fa2ea5e4f6316c9c6348d8fc26ea35e178976588ee758e2378da3626e57
  | 7, 13 => 0xa6a425e0fc5b2888d27f8aa3626e2b922709d22d94a5d5e2328f2a693e539faa58ae3aa91bb9d258
  | 7, 14 => 0xa222b9564f9d09b8f689a0c9b5e27096e2d8b26d9d23c93a595b239a556ca2da0a9dbb936478ce65
  | 7, 15 => 0x8ba6d8c89b9624b98288aa49b99e7f9caa88da745b230946709723794267a066493a788c23d8ca37
  | 7, 16 => 0x9e26599e4f68178a6d6c8caaa8ed8caae3893a4f9b2aa9de3c8e26d8de369367c9a62d9a23c99d78
  | 7, 17 => 0x6ee73986ad9dd6ca8c2126e3e9c24f9169393a318fd8c99e5f26e9298e88ab2949ca2ea51bb90cfc
  | 7, 18 => 0xa1e9a5b0fc086af9368226ea99e22e96e5b9e16c9da2b8d2ae8da6b97d6c9862d8c56c93e5da2265
  | 7, 19 => 0x94e365b2349763c26eb09709b8da729609b9ea72965bb8c62a3f28c3f16c9f25f5e2829b42193e59
  | 7, 20 => 0x5b2439e09b9968ba0a2ea1239a66575b274aaea1a067c8c652930fc5b2589923695a3e26eb18f1bb
  | 7, 21 => 0x8c6a699d6c962865e22c94e6126e8a9c4fc8c64f9768f7c66f8ee5826e71a5280aa49b8fa2e8ca6b
  | 7, 22 => 0xa809b97e2da4a4e96c2126e7ba549b3f242ab2749f2709864d94a3eaca2d976ac90a599449ba3a40
  | 7, 23 => 0x9f278926619763cade6da625dada986ee2da4eb5ad23163292982b39e0fca1e88a5287a3a9e7c678
  | 7, 24 => 0x3f22b94a748b98ca5d8c3f26d26ea76ee4f8ae2e26c9ba2e368da715b2319765a9d49b8ea369ae7d
  | 7, 25 => 0x94a2e8c67f5e23897e489366126e2d0864f3f25d8da308ad8c9d23c97e34a71a09964f9e5a093d6c
  | 7, 26 => 0x8de7126e3e8d9f197d6c9b64f8de41682528ea3d3f0fc8f0fc8ee7c9389b9fe538e66b99a3590e5c
  | 7, 27 => 0x26e38a965e6326d9027c8c65399e5b5b2555b239a7a5497e7896e4d91e676ed788ee8b8d0fc962a1
  | 7, 28 => 0xa7a599cab98c6513f26eaa4fc9f0fca0e6d9ca745b2348fa64a4eb85b24d93e7c9a65d98e5626ead
  | 7, 29 => 0x96e61a52b26ee5d9d0fc8c67999e88985785b1f191676976baabe4d9f28ba2a4e8b6b8a0a4f94a2b
  | 7, 30 => 0x5b1bb8e247936865b2319764f962879d252965f1a7e468ea378f2859b6788e6bb95e3a8ba9aa509b
  | 7, 31 => 0x8fab0a62909f66026e4d8c49ba409b936518d2428d89b8ca4d9c98c3f29226d6c9e0fc9862e95e34
  | 7, 32 => 0xa098c96dbb9e253a322aaaebc9e27893ea69716c8c5788fa3e5b25826e829c66790cfc9b4fc99231
  | 7, 33 => 0x9ca783f2398d62da501ba6274a082190a7826e708d8fc9856c8b65d996a13f16c8c56c9968a90a8e
  | 7, 34 => 0xaf49ba2a369468b3f2389762a26e739628206e3e08650a1e2b9d234905789349b5b23d06e3ca1a76
  | 7, 35 => 0x8fc9b97e829b64f9628226e2e9d235631788ae4d9d178a56379b5bb9362ea816c8d89b8f16c9e16c
  | 7, 36 => 0x94a378f2438f09b5b24f8e66dada7594a3e630fc8f2786ee6b96e5f9765d26e4f93e6793278af8fc
  | 7, 37 => 0x90e3598a7ca6e599e2839d16c8c636a189ba51bb99e8a8c2369e27293aa89d1bb8d25b93e2c8aa47
  | 7, 38 => 0x9868aaca829763706ea6a08fca009b9de65ae28a6ee7490821a9698935bba5a7ca463c3f29594a5f
  | 7, 39 => 0x5e29e9662a9763d8ae74aca3ea0a3c90e85a1e7c9adf190a4d985788f25d91e4a26e40632bf26e31
  | 7, 40 => 0x976319d24294a4d934fc9c4218b64d93631a2e593f18c5e234962678faa926c9b5b283a3a8793e74
  | 7, 41 => 0x9667490a943f0219c4fc26e3e8fa78996c05b2778d23196421a82369dc9b
  | 8, 0 => 0xb42c7b3ec9b1accb3acdb0ac7b06c8b30fcb2eca26ec1b26c4b22883f1bbb1ec6b06c5b12c3b0ac1
  | 8, 1 => 0xb26d3b42d426ecd94e53b3ec2b0ac4b56cdb32d5b4acbb06d4b2ed3b46cdb12d2b1a88b0c9bb26d1
  | 8, 2 => 0x26ed0b5aceb1ed16edbb3f2ccb62c8b42c9b22d2b36d4b2ed7b549bb1ac6b0ecab4ac6b5acbb26c6
  | 8, 3 => 0xb56c5b72d7b5ad0b0ac4b6edab0c9bb2ed5b5dbbb2ec3b56d6b66c5b3ec2b66cbb16c9b5ec8b0ad3
  | 8, 4 => 0xb5aceb1ed4b56cfb409bb4adcb22d1b2c9bb56d3b1ac9b4ac4b42d5b149bb0ac9b40fcb62d5b6ecb
  | 8, 5 => 0x3f2dc26e88b349bb1aca26ec194ec7b66cdb5ac2b46d2b72dab42c526ec9b72d9b16c9b1ac426ecf
  | 8, 6 => 0xb2ec2b56d3b32dc3f2c6b0ace6eec2b1c9bb15bbb0acbb46c16eec6b4ed4b2acbb72c6b22c9b0ac7
  | 8, 7 => 0xb4ac2b609bb42d9b46c3b72dbb32c6b0acbb0ad326ed1b2edcb3ac3b2ec1b72cab6adbb62d0b26c5
  | 8, 8 => 0xb2ed0b66c3b12cdb2ece26ecab72c9b4ec6b2ed0b0ac9b56cbb2adc26ec6b26c2b26d3b42cab1acb
  | 8, 9 => 0xb62d026ed4b4ad126ec6b12d326dbbb4ad6b52cbb36d3b1ac4b3688b2c9bb1ad3b0ad6b62d0b4ed5
  | 8, 10 => 0xb22c7a22d5b26c4b42d1b72cbb16c4b0ad4b709bb6ad226ec1b4acbb0edb26ec6b1ac2b189bb34fc
  | 8, 11 => 0xb19bbb4ed2b32dbb52c5b12c2b1acb26ecbb4ad5b2ad2b06c6b1a88b6ec2b26c6b16c2b36c2b12db
  | 8, 12 => 0xb36dbb56dab6edcb189bb15bb26ec26eecdb4ac5b0acbb62d0b16c2b12cdb2c9bb0aceb56db26ed3
  | 8, 13 => 0xb6c9bb709b
  | 9, 0 => 0x94e5394e536ee886edbb6ee8894dbba21bb94dbb6ee536edbb6edbba21bb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 6 => checkCutEntry dom_59 roots_59 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 85 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 85 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_848 : ∀ i, 848 ≤ i → i < 857 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 848 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 857 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))))))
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
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1526 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1520 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1526 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752)))))) (range_split (range_split (range_split (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split z6_1104 (range_split z6_1120 z6_1136))))) (range_split (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))) (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split z6_1488 (range_split z6_1504 z6_1520)))))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 588 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
private theorem z8_112 : ∀ i, 112 ≤ i → i < 124 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 112 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 124 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (24188152077148400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128394__k11_aux

theorem PEqualNP.Outside.V_meta_128394__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24188152077148400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24188152077148400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128394__k11_aux.upper, PEqualNP.Outside.V_meta_128394__k11_aux.lower⟩
