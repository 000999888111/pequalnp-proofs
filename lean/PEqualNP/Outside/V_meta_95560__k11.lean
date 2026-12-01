import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95560__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357777703577777077777770777777703577777035777770777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x757075777777777077707777777777707570757777777770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ff0fff03ffffff0fff0fff0fffffff03ff0fff03ffffff0fff0fff0fffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357075703577777077707770777777703570757035777770777077707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (90, 26), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (90, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 15, 29, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 90, 67, 67, 71, 85, 71, 75, 75, 90, 92, 79, 93, 79, 94, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 26, 65, 66, 69, 69, 70, 73, 74, 74, 76, 77, 77, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x800d019e49db359a
  | 6, 0 => 0xdc0183aab6d73b30b695d153981c673a83d52acc77d83d702045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0ff0f0000000000000f0f00000ffffffff0000000000000000ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffff00000000000000000000
  | 0, 1 => 0xffff000000000000ffff5555555500000000555555550000000000000000ffffffffffff000000000000ffff0000ff00ff0000000000ff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x462155432105
  | 6, 0, 0 => 0x98321568321c5698321069832b56a98321694321569821756
  | 7, 0, 0 => 0x9832156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x50d071d4060cebcaa10afe540ffffffc040003ea2b01fca540af2f8e2bf9f317375efd65ebfc5773f9cf6effffeb11010000
  | 0, 1 => 0x14ee0002bf3a88c06309100000000fefffffffac47fff503ea3fc1fca7f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0f071fe060cc3c000007e000ffffff8000003c00001f800000f0f8e01f9f303331a5c6162ac033168c72657ffc000000000
  | 0, 1 => 0x3ffe0007ff3fcce9738d9a8000001fffffffff0007ffe003c03fc1f807f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (101, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (67, 65), (67, 66), (71, 69), (101, 69), (71, 70), (75, 73), (75, 74), (108, 76), (79, 77), (109, 77), (79, 78), (110, 78), (99, 97), (101, 97), (99, 98), (101, 100), (108, 100), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 46, 35, 35, 44, 39, 45, 101, 39, 46, 44, 43, 45, 43, 46, 67, 67, 71, 101, 71, 75, 75, 108, 79, 109, 79, 110, 99, 101, 99, 101, 108, 103, 110, 108, 107, 109, 107, 110]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 65, 66, 69, 69, 70, 73, 74, 76, 77, 77, 78, 78, 97, 97, 98, 100, 100, 102, 102, 104, 105, 105, 106, 106]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x19d2bf55
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0ff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa88fffd40afaf9cafe7ccfd0fe0fca7f0afaa88afe540d65d77d65ebf72f77f73dbbfffffff010000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800078f9c07e7ccf80fe0f807f007800007e000c64c52c6162a30332d31c995ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(28, 12), (44, 12), (30, 14), (46, 14), (28, 20), (30, 22), (28, 24), (30, 26), (90, 26), (44, 36), (46, 38), (44, 40), (46, 42), (60, 52), (62, 54), (60, 56), (62, 58), (122, 58), (90, 74), (92, 76), (108, 76), (94, 78), (110, 78), (90, 82), (92, 84), (94, 86), (90, 88), (92, 88), (108, 100), (110, 102), (108, 104), (110, 106), (122, 106), (122, 114), (124, 116), (126, 118), (122, 120), (124, 120)]
def r1sG : List Nat := [28, 44, 30, 46, 28, 30, 28, 30, 90, 44, 46, 44, 46, 60, 62, 60, 62, 122, 90, 92, 108, 94, 110, 90, 92, 94, 90, 92, 108, 110, 108, 110, 122, 122, 124, 126, 122, 124]
def r2sG : List Nat := [12, 12, 14, 14, 20, 22, 24, 26, 26, 36, 38, 40, 42, 52, 54, 56, 58, 58, 74, 76, 76, 78, 78, 82, 84, 86, 88, 88, 100, 102, 104, 106, 106, 114, 116, 118, 120, 120]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [139081745697804]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x26ba97ff
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x111111111111111111111111111111112aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1ba6e755acfffff80403ff053fe0afc3ebf87d7fffffffffb3ede7fbfdba6e60100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xba2e755acfffff00003ff003fe00f83e0f87c31cc7f99cf30cde198fcba2e40000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (28, 12), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (90, 26), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (101, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (51, 50), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (122, 58), (67, 65), (67, 66), (71, 69), (85, 69), (101, 69), (71, 70), (75, 73), (75, 74), (90, 74), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (110, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (101, 97), (99, 98), (101, 100), (108, 100), (103, 102), (110, 102), (108, 104), (107, 105), (109, 105), (107, 106), (110, 106), (122, 106), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 28, 44, 15, 29, 45, 15, 30, 46, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 90, 35, 35, 44, 39, 45, 101, 39, 46, 44, 43, 45, 43, 46, 51, 51, 60, 55, 61, 117, 55, 62, 60, 59, 61, 59, 62, 122, 67, 67, 71, 85, 101, 71, 75, 75, 90, 92, 108, 79, 93, 109, 79, 94, 110, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 99, 101, 99, 101, 108, 103, 110, 108, 107, 109, 107, 110, 122, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 12, 13, 13, 13, 14, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 26, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 50, 52, 53, 53, 53, 54, 54, 56, 57, 57, 58, 58, 58, 65, 66, 69, 69, 69, 70, 73, 74, 74, 76, 76, 77, 77, 77, 78, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 97, 97, 98, 100, 100, 102, 102, 104, 105, 105, 106, 106, 106, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 3
  | 4 => 8
  | 5 => 127
  | 6 => 597
  | 7 => 1356
  | 8 => 883
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdffd9452ca3aa0db91fc94aa
  | 4, 0 => 0xf9f1043bbdfaed37b8747d3c8cfe86c4591ec27247f203e33e3edf8b04e893d9
  | 5, 0 => 0x8b21df1b875bdd9585a08a4584193adf82220f09804c6f0c7f95ba037d17dc9c7abda9807a8ef4db78d9c48c781455eb76147b4b75da05ad71ae40866fdaef2b67d6e404677d555964b6c81d60f293045a755ee15a27ed935974bc5057cc8fd75599697d5505e4d0520211d04b4123d4497b3ae445742816435a103743242915431bb7bb416e26f23f550cf53e5f454d3b249c643aa0d8043a2d722b39c0b5253940d1a537968ed834f37a4c34a1baef33b75f772e0e742429f7dd4021305bfd1f5dee611d7ac8071d05275d1c4404ff19bf215419bdb17d195d5a70173018a316601dcd144ce9a813963e010cfa9adb04501df0016e921800b0533e0001ccff
  | 5, 1 => 0xffb88ff5fd9b6d98fb896909f8a8e035f5dd1b1af4f2f655f141292beee78e9eed318c7bebcf61fce9e859f1e9d1e19fe76acec3e6e62e44e6afe49ee65d0284e5bee1fbe4fd2845e4864093e3ffa4ace2d0b53de014228cdca69682dca56054dc088955dae13122d75b1d2dd6e2c4e7d520fa9cd3d5ff0ad21c1ce7d049b1c3d03e67b8d0191b9bd010eb55cebd95cacd8c82a2ccc04ffbcc63548ac8d70743c77d06c4b7db06b9b77d1317b57d9a29b000d52aae227320a6334f1ca53e43c0a34a608ca0b76b069e91fc8999fc2d1a993f8eca96b2a1e796a547b99318fa7292d37286921322e491663e198e03a90a8d3e6df08c560dec8bd47054
  | 6, 0 => 0x1c5dc9691c4404ff1c1d3a0c198355c21947aa0a18e8d3af18e68bc11888e054180adaaa16fff4951610395814e3debb149a9819133958aa11748333110023940fdae2b20f49b8ce0e4864040e3c90f90e1c582b0dfdc9e40d5d04dc0d20f4330ba2228b0b1a7e2d0b0fa7560a7c5a5e0a444c7a0a3f55650a3d28ca0a01d8b309e458ee097e950b09647c0a092d4e600909c961087c369e07ec639307d01dd207ac29fc0764a5c407529d7706fd109606b7a9c2066026040622d98f05b707310523d4e7051f36be04e5c737042b0f34040efe77040edab803eb20ac037d0c2a0315cc6f026d4880014eaef201482fb100fa952a00944e7f00851b4700004eaa
  | 6, 1 => 0x389858cd3832d74937e1ea7f37ab9f7a378130c23701c37136e3b105366383cb364328183619bd5d35cb2e9f35b3ecdc34c80452344a409a3441c28933a84f0533a3f504339e2876335763be32ed0bc5321d500b31e2d52631bdfc9431a8603630d6b87e305b85c02ef0d94b2ed55fe22e6a66262de8d6af2dcf0a072cb84c4c2c8eb9ed2c766c332c0753bf2babd8082b8bae232a48d47829e6342c28cf533a28973cd2284787a4280258e527dab60e273c69a327219b93270776a426c5beae25f8e6c423fb86ad23e1f345227aea7d2208b7962004f07f200331371fe5469d1e63c19d1e5243621df08b671da818581da24de91d9141561d835d731c6fa12e
  | 6, 2 => 0x5833f169572416ff56f9392f5661982856201c4655f1f0d754d4640d541d74bc5242cece51808ea1513f55ad513cb2a950a3ad32506cff6b503f3e76503cd6124f4577914f3b58724eed28234d69c97d4d1bba1d4cc9b6a64c7a701f4c3ea3514b4d0f7c4adbb8654ad4476a4a722e7148ea87454864a676476de01b46e626cd465974e44611a19645acedef4545732d4507c59f44fe7d8f43dee3134367983c434284da4339d788431bb7bb4308d98a42f4ecc842e7929a42bf325c423c074d41ba07b340dc6e033f5b45533f15bd673effb0dd3e556dc53e3a436f3db5d2983da888fa3da051283d9323b73c6d37a63b519c1d3a5627bc3980b8d138b305d3
  | 6, 3 => 0x770d0ee476ff90597601198475f6297b75b2c199756a613174bdf92173bf51a57399ae1072709a1671fb1f4671d8bbe471c4bb2a7120d1ae70f766266fd5c49b6f6fa57e6f17df0f6efa93ac6dc239486cfedf636c41b8636bd5c46b6a0ea27d69e1a08d69500e3b68fa19b668bd08b868932c7c68327de4672082c96719e6ae65da4fae6530182d63dea91463bf5df8637a160a63414f9c62f6844562e0a2fa61c620f761bfe50a612403476112aa96601a6b2e5f0173995e86b4b65e6984d75dd412f65dcddc785cb52d155cabd0cb5c8c5a475c7b49045c43200b5c1320ca5c076b8a5bf2c2b05bbd578d5ba2c0f75b89197e5b21f356591270ca58f42350
  | 6, 4 => 0x8fa5e3ff8ed336a28e10f6698df1fe3a8d80d0938d7f508e8d151d9a8d1514fe8cf978fa8cf6797c8c8004eb8c4542998c3f14158ba222f08b72df238a74c09f899c398288e8e163884ad43687237c0386fe506885d6e34b859615638589b53c8577c06984c2d66084677320843e0df88425cdfd841085fc83f92f9f83c3783183a5b89f82beccf18217f2e581bd1ab88189e1a1804ff8f2803e318b801849eb801418aa7ff322157f69ecfe7f43a34d7e37666f7d3219407c8810d37b964b087b6afac07affe0ab7ad353cf7a98a77f7a16928b7a12a93f79e048e579cecd83798276c278e60b1678da42cf78a63e14789afcba7804fc7977b71ba77778dd71
  | 6, 5 => 0xaa013ca5a9e53360a9ddb879a9b30387a9606b50a9067bbca89a1958a834975ea819681da7cbb3eaa796c8b5a778ce71a75f0115a706c680a57908a5a5143cbaa481c2efa46584a8a447695aa21f65fba193d13ca17819e5a1354136a087d3a8a03cb75ca0273b969f96e2349dbf8f649d83740c9d188c699c927e119be4adfa9ae1b1769acf665f9a6267159943d81b98eddbf99890b8519811acdd9801da3197cf18e296a547b995e6e68c9564a8ba953e6582949ef65f94940656948a5f9a93e7214a93c351969318fa7292ff1a9e92de0433929f4d6591d12d9b915a94a6915044d1914c4d67913f7326913e69849122e708907e80cf9041ef8d902bc837
  | 6, 6 => 0xc001035dbfc0ff68bf6cae97bf557c39bf2652afbf179a4dbe41c1d8be0985f0bd6ee8dcbd64a5b6bd0ea7aebc826e4bbc4504cfbbfa9f58bb8d7f36bad8feb4babed406baaf9e7db9b5615db993056db96108cfb93ce5bcb7ef6b89b7235b84b68d6e71b6294683b5c510b6b4983a83b4767fe1b43047aab36cc8c7b2ae3f10b28e52a8b2612e71b2570992b1c02771b1b6d74db12a6b69b10a32adb0c26e49b0ab2c4eb09b4353b00222c1b000d52aaf207deaaf097335aeb14fe2aeab8354aea587beae521312ae43c0daae27f8a6adf4fb33ac604d76ac4417e0abcadb95ab94de60ab6f12a4ab66ab8bab468437ab3c03dbab28396bab1f360daafd80b9
  | 6, 7 => 0xd8021e25d769e0c8d73b1c93d71d5b42d6548d5cd645e079d5755faed53249b1d52f7b34d51eb571d493a443d48421ded3be7cb8d2d41405d2a8c44bd26ab654d25e3bbfd19c813ed16ef306d1623cedd12d4ba0d11bd867d09401b4d0707722d04a2714cff5ec56cf08f621cec49cddce9610e5cdaa55e5cd72a6decc53098bcc4cb08bcc3a5500cbdd043fcb4059d2caefc322cab187e4cab14746c9672347c8864fe0c879c10fc80d79ccc80710c5c6dcd3b5c697532ac5b98c3dc56fa610c53009ffc4fa61bec4c9cc20c4009e3ec33edd64c3116f28c2d32a6bc2a877bac28de04dc24130a3c1c76fe6c19076afc18e893ec10d1543c08f3489c067cfb8
  | 6, 8 => 0xf576a67cf516e376f4709f9af4437983f41ebdd4f3d9228af3be2d4ef3a2eee0f3673575f35eda9df33ded09f286eafdf2788b8ef1b672f7f13bb123f137757cf106330ff0b7584af03f8e73f0306a18ef5e029ced5851daed58461bed2d07e3ed1ffd77ecb57cdbec66780aeb9757d6eb58a8e0ea87683ce90c3f27e8da08d0e8d14e36e7fa46e6e7816bb8e766e745e764de3de74f12ace704dad0e66fbd0ce62fe16ce6030006e4f6204de4021fa4e3ffa4ace3d8d9b9e36c99bee35a2107e3328e28e117babfe0f5e33de0e405d0dff9aa58ddb88af9dd388b5edb804c61dad142a1daa3d957da8a0e2ed998eb8fd97dee20d92ebc4ed90e64ded8f04ceb
  | 6, 9 => 0xff213408ff00fb4cfed3f6a6fc63bbc3fc1ec145fc05e047fbb7b0cbfb9d83cffad201cbfa99f0b9f959fb43f932cc7af80f0765f7b62550f794afa4f7836eb5f76ef0ddf6dd55d9f6b6504af5f0a4eef5ceaf39
  | 7, 0 => 0x997ab56098bc15f0975d7d209380fd409268dc2090ada0208cea52808b20ca80891d3ec087c369e085814c608556bab08479907082ae40a07ebc0770796f16d0796185c0752c675072f7f9a06eb86ba06cb4f9006bf224e068c272d06702c4b064302cb061fa53006088b0005d95f5205bed9d205b2248e05af99e505adbcb60587632c0579fad20562d82e0523ecde04f14f0b04c274a204af6a0704763c4a045ad5920401179903d14905037872b2036661e00360411d0334ed9102f6ee5302dd727602d6b59702c3a51a02a8b174026759ff0209315201eaee5601db182601c0a2e7012a99ce00eaa90900e3454100bc2ad500851b47005fbf9d004a887e
  | 7, 1 => 0x1623eb6e15ff901315ff762c15c9631715568145152fb4ee14b80f8d146ac20b141844ef13d58d9a13a9910b135c318f134dafd913482c9312c994d31268587c1246b2cf12373fbc122f385d1217d2181217253011b81b06118dea88113d029c113908151129b4bb10ffd79210ffcc9c10fcc8a610cdc72d1020f3f50facef040f49b8ce0f41715c0f22eddb0e2e12f20e1c582b0e150fb00d69f8b30d4704aa0d1d99450cff68d80cd582ae0c51f0e90c15d65a0c142db70bfe21200b81e4470b7efc6a0b7620ce0b6c7e5f0b5bcc600b43be7a0b4219de0adc8fe50ac8ff970a6e173a0a3d28ca0a35e04f0a15f3e70a1027590a0ca19909f2ad4309ec8617
  | 7, 2 => 0x233efb53233bb58922776461226736fd224177ba218ad0ea213bbbe820d44a1520a3afea20827239207c9ad7206a9523205f05c3202dbcef201b7f3d2014f6c61faa8cc91f7ed8bb1f6c24641f5c86281f3b29621ec5cdd51eb2e4f71e38922b1e1b06c51dd253aa1cf51ab41cbdc7791cbc460c1caf01861c61bdca1c1b4f211be5404a1be51b771b2430691ae869901abab8251a8af6b41a7c3e521a5473541a2fb7381a04842919dea58d19a37236193ad3a7193520121931313f19230430190ee44f19011df918de981818a97400188b56e2182aeff31827dd8517f3691517bf34b417b089701705552616d9da4616cd84bf169b1275166030cc1650ed5e
  | 7, 3 => 0x2d0125432cd3970b2cc663a72c9243d32c5edd722c56638b2c356cf62c0bc31d2bf1e44e2bbf38c12ba14e5f2b8c9e672b85ee2e2b6264c42b57f9062b30777a2aaf75172a95d5372a8516a92a79b1502a4381452a30658a29cea10f297464212969caa729378dea28f72d0928f126a728e7344628ab0abf2890692f27ff60dc27da2af827c46a9d2763609f274ff469274327e32733fa0827159eb026eefae126c263c0265d76572650a4c826495eb92636ab3b25c4c1a325b58b11258e4f99254d36b025203565251c8db024e888f524a1ae6b249ed5922460eddc24193e0123f4142323e1f34523daaaca23ad10a72393d5262383cc202355f3872354caa7
  | 7, 4 => 0x3a413ffd39ef957239cb3c1739c31b7439575fdf39529d453949673a3938c45d390150a3386169bc3812d84c38087fa737ada190379768c23702fde236d08ad836be436b367e3a473641265835b46c5e356e3a1234fd8f9434dfddb834c79839347febe2347ab70e34720ae0341521d8335a973e3334c9633315346132fe592a32a63d7232836293328181fc31d9ae5c31cc001d31c618b53105214130e893b330c1874830abd12d30773b9f306818de3052d0dd3005c3122ffe65202fee56932fa440a72f89bf642f3605002f2ce4cc2f0fa6db2f0117d22ed47f692ea2529b2e50538c2e4b87842df7d7e62de2370e2ddb2bc12dc2dfc42dbf39df2d682d01
  | 7, 5 => 0x487ee23d48471d16477ff63c476cd3e247690df24730400246a86dbe46163cbf45d3b34e45acedef4598f8e7458622fc4537fad144e73b9444d30332446036eb44442512440b69fa43c390384345535f434123f74325822442e7929a42e5da0542aa1d8c428bfec142610e8441fde52d41a6f39b4180b0634128b85840f555e240ccaa7b40c63cf43fdd1e233f66c3a93f6100963e95c4403e4f9a543e43a00d3e3a436f3e22561d3e06d4c33dcec4d33dbcd7213da1925e3d8e98483d80b4653d6d90453d28969b3d0fd5443cf995223cabcc2d3c763adf3c1db8d93c1464d73bf207ad3bdd40a63bb6d4f53b8ca5d23b1a1a5b3b1581833b0067963a9dbba6
  | 7, 6 => 0x56407f0a55e5f96d55d91d7855cf86e755a2b631558b8af85548c69d55387c6e54ff352254dc643954a965525428944e53e2c52953bb195253b1fdf553a14bf653491161531b31dc52b0354c5288307152550f9b51ff286251bb538651b27c0b518535365151dc1a5143c95d512bb63051183435508cb812505711a45014689250145d9c4f794c924f746b474f4bf2ac4f3dc68f4f1f13f54ebea1d94e3b135b4deb8f024deac8fa4de62da14dba64c64cd6719a4cbe08404cafc42b4ca5cd304ca055284be6e82d4bb1fb6c4b8ed1a34b6ef1854adcc0b24abd17144a3c9d754a172c4a4982a83a495571c948eba98648e1b98148d1af4748a6f85548a0f85a
  | 7, 7 => 0x61f39bf961c56d4a61c4ca096145a553611e625b60ee0f7f60b4ef9f6072928b60504ce8601628c45feac0205fe8db155f722f0b5f57bf115e21f32a5e0501665dfc1d035dd1ec855db3298a5d81b6995d343a3d5d2f97c55d18d9145d0ea0995c8038c55c446da25c1320ca5c09abb45bf685265bf3cfaa5bc1c96e5ba53bef5b73dee65b5bdba75b4bbe165af9d14a5af39ac35abb34795aa9b1995a85d80d5a659f515a537eae5a25d205593f69f9592f713858d6503158bfd76758aed3c858a2985758a1a9d15833f169582b1bcb580d267657acf5a357a8f66c578e73f55783654a577cac46576a844c573fcb9a56fee7b256e6d48556c51a70566cd1dc
  | 7, 8 => 0x6c8a5b1b6c7a267d6c3955c36c034a496bdbbe3f6bd5c46b6baef9786b9213156b9178b06b689d906b5bdf6b6b59e52e6b181bb96af397156a33f91d6a31dc946a317c196a19d1296a0ed81b6a09e1ad69a6f097695f053e6950f28f692a324c68afb55268979000682b067e67dc0ae867cfca1767b0686767a26e0d679e9220679d2e7c677e6710677801c7676907366760805466f3f5df668c65166615b50d660b6b3d66028f3c65d6f4c065a3f96a6563cc9e6524d4b464e7d4c564e4a61b647e4f74640b0b2163fd19f563e67dd563d279b5639f37af633afe7f6333ab206310ce0162f6844562aed82c629bae85626b9164624058c76236c44d62075b97
  | 7, 9 => 0x788efb6c786f4539785df83a7828379278273e627802883377d0a06477a84a147787a42877322ee8772e568976f3d2c576da249376ba1dcf76b9ebd775d861e675ae762f74d1baff7482352e7480cfe87473effc744b2fc674195c6573f4cb4673d7b1d073a42ebe731f1e967318b35072edbd6672e38dfd72d99e0b72d43bb3727fd650725cb801722e46e57205036b71f9328571d8bbe471cd02fa71b1f0f171a3d9467197f393713cac9f7135667e710c170170d5e8c5708c04e0705dff9c703d20ac703a2d04701ae59e6fa374b16f0d31046ed02b2e6eb8d1a76e9726f96e7d88a06e35892f6e13287e6de910696dd2c1906d53d52f6cc162bf6cb4568c
  | 7, 10 => 0x83b5fb2483b3d1098395fa128323c835831cc39283134f6282af60f18268d37f82649a2082483f678224bef181f845f081f6410c81f4bdf981f1649781cfd0f981749492815d8ac98159c9f081375f40810e2bc380980f6f807dba59805f57a7803e318b801f52e97fefb15a7fd5b3f67f6643967f651a877f0d5c5f7ea086a07e7d88217e36f1407e19168f7e09bf007e0913087ddecc1f7dd0fff87dc6b32f7db13de77da3ab0a7d96e0037d65569f7d58310d7d44022a7cfd474b7c3d279b7c0e26227b917a6e7b8e61bb7b6994847b694c667b4e07a07b35fcb57acebcfa7a26390b79eca0c679e8aced79e783ce79a807f8795538f8791deb537911f3f0
  | 7, 11 => 0x909f7c4c909db64790446a859041ef8d8ff1716e8fdc738d8faee49f8f74d9098e9a7dfd8e4a8ecf8e40b9f28e112fb38ded54008dbd32f68da15e9c8d80d0938d5a05a08d382e1e8d1856528cf3e6278ce454398c4fa5918c384a368b4ec28a8b21d3018ae1f4168ad0161b8a0e8f9289fad5da89def77f89a4f14a8982f6e2897ad63f8973e9a4892109358903e7df88dc4f82886f37a78822531b880cee8687ef607b87e64047877ec3c3875bae1686ecd5198698f6258694873c868e9052867edc2c864f74bc85db367085ad787d859ed5838577c0698553a59c8524b87e84b54a5f8496e31e83f17b0283e9d2f583dc000683d8973a83d55b4e83d54d02
  | 7, 12 => 0x9b771f9b9b6c60a19b02a3d69a71029c9a604f169a5a1d339a33db0899cd7e5d99a96ef69982f66d997135c69970972299705d8a99624858995bc4f1993a6305991a769d98b731ef98640f4298587d75982c54e29805368397d0d84a97bde10a97b68f5e979656a297745e9e97736b9c97457b0a9726fb0a9687521c965daa89964f252a962dd02c960e62e5960465df95c5154d95a3c70c9575994b95738f3a95100f3094e3145094b41c9b943c91c7940b710d93f5d1c193e6b1a093b6f3a193952f3d938c4e49937441ff9347b7de92bfb62792a8f0ed9248a434920424a69202c2b591c827d091beeec19199fc1391945fd991386b2e9113a2ba90cc33c7
  | 7, 13 => 0xa852ecffa82e5aaba77c7965a743bb96a73b2015a67cd53ba5c41861a5b70c88a59c4624a5870c2ea579b2b4a575175ba55cbd61a506fc81a4d4539ba4cde5cda454e127a44f2b4aa4301f38a3d6fa85a31fa0baa2d4b0bba29e7d11a1c4a359a19d3a43a18c6aafa17419bfa13bc272a0d8e4b1a0c38493a087d3a8a06108b5a04bd83aa0418552a02c1f6aa01b6d6b9fa980569f9ed0dc9f2dd7079f0bcb349ef5815a9ec982f99ec935de9ebf4db09ebe1e089ebad66f9eb96a409e7462ac9e5a14da9e4ae2749dede79d9db1d74f9da08b509d94ea5e9d7dfc049d1992669ca4ddc49ca0039b9c8743729c81d9549c542b6c9c1303029c1267809bab27c5
  | 7, 14 => 0xb288bb04b2789a5bb2652470b25f9167b2115aa0b20b2b9ab1e8ccb3b17be717b12b8a76b0f0de3ab0c681f1b0b8af4db0a26912b07dc9feb03607c1aff01394afbc9eafafa095e0af88221aaf5c0aa0af489187af153b88af152afaaf116fb9aeaf9361ae996afaae871c7aae54042aae322b3fae1cc239adc0bf04ad8d2de5ad89a750ad39f9b8acf14114ace75290acc76628acab0d94ac9d4b7eac5bd2c7ac564c50ac52b293ac42998bac2c6002aba17a17ab637ee9ab43462dab392a54ab1a4f76ab00f988aac1d3c5aaaa1b96aa5c049caa2adcf2aa1d5a1ca9adfe84a999d69aa92cf8e1a90e6810a8ba9feaa89574a1a86f5cd3a8610c26a8564541
  | 7, 15 => 0xbe8e421abe1b4ed0bdb6ce14bda6d551bd500a3abc58932abc39ee4ebb8c03afbb3418a8bace1b3bba9b00b4ba7e2584ba70ef1cba3f7f97b9ff00ceb99cdd83b9510659b89a4bd5b88e0f43b87ad558b864182bb84bc6d0b81099c8b7b89e03b7a3eb08b7a1f54db78e6097b777c4cfb754e947b739b4d9b7156339b710088cb6b87180b6a86b39b6a7b82db69d0daeb6925245b68e589fb686975bb681a046b67cc0c3b626a3cfb5f12616b5d7abd3b5c738d6b5a4d64fb5a043ffb55bb435b538a613b4e8b1fdb4493837b42eae74b413a0f0b40263f9b3ee74ddb398956eb394e858b3615525b35a953db2f3e06ab2df2d80b2c888ccb2b322e4b2a270e5
  | 7, 16 => 0xcc9c318dcc6544b9cc57ed5fcc473b60cbbbebbacb8040fecb214f4fcab28e00cab19509ca9be243ca351ed0c9842061c945605bc8b1ec0fc8a872edc8864fe0c83e3575c7fbc8e4c7d6f5bac7adb006c74d9a5bc72e71cbc6fe681cc6f5f05bc69f804ec68c1d0bc687c805c671ebdfc647d548c639282cc589f4ebc56630fac5464492c528d6a2c4a68e92c4843f77c45af3f8c3f793dcc3e25d53c352c8ffc3246cf4c2ed5498c2bb79ddc2a9e4aac25b0dedc1ef4465c1d4f210c18604b2c16769f5c14aa8bdc0e461f9c0892592c07bc497c05b6139c0584cebc04b40b8c047c27ec038cd43c0374a53c0219fb6bfcbdab7bfc77b96bfba1f23bf3e9b05
  | 7, 17 => 0xd97d8e5bd8df8207d8d8bcb5d8c02ba6d85bfd9ed7a57b10d769e0c8d74b9fccd6d2720ad68b1f59d6724d8dd6660046d633f60ad5723b89d5669d3bd4f474f5d4e71ac7d4a27a0dd46da0e1d443cbe2d44340ccd43ee6d4d41d00efd411b917d40d082cd3b63d15d3959e22d37eb484d34a6e3bd317b4a8d30cbe06d2e1f728d2a0df49d23b31a5d17678aed130158dd1154594d0f9b3c2d0aaf3fad06dac55d054f5f2d03dd18ed03b8d8dd02833bacfd70db4cfa81127cf9b1b1bcf407144cf2e27dfcf007eb0cedd078acecab364cebd355eceaea6d4ce0d0bd6cdd53e1bcd97494dcd88a925cd7fd6fccd679067cd3d5fe9ccfe52ceccf20270cce1d7cb
  | 7, 18 => 0xe6036a68e5f53b92e5eb573be5d3c32de57b29d3e568faa2e560b635e550d445e53031e4e514bc35e4d4099de4d3fea7e4cb9d88e43165f4e4137ac7e3fe676ce3bbddece38016cee378e0b6e362e40fe34768f2e329c42fe3264b10e2a5ceace2712dbce23431bae1f637bde1dd7a3fe1c87ec1e1843e2ce123dac1e0466f40e0277a65e01c9ac7df8152ffde78acbbde6b731ade3c7ca0de2a1898ddde13f9dda7b50cdd6ea5dadd61d515dd26c614dd0e72d4dcd3cf97dc9f5b07dc8e4e0adc3e8f5edbef145fdbbff282db78bcafdb5d7a1edb57c61adb4c28afdb2d59dedb15adefdae355f5daa84752da935459da6a920cda208f12d9ec8cf9d9c529f5
  | 7, 19 => 0xf3991c26f3667e36f35e7998f35013a3f264f621f226e7d7f226255df1ef38d0f19545e5f1910b3ef13b674df0f98734f0c94cbff0af8180f09c7637f09ba2f8f008d9a9efb97255efa9e31def5e029cef3a5838ef1f004cee9f484bee5d2287ee5c41c7ee51aa60ee46f5fcee28c7bfee0badebedb1d2a7ed4b5bdbed1a57d3ecb57cdbecb0f16ceca7257eec951fcaec4e8ab8ec4a077debf8487bebe343a3eba35667eb98f343eb84bb7beb0682b0eaf3ab7dea9f905bea86bbddea4dbb54ea2c7e8ae9f81d79e9e29c09e9d2a346e97bd82fe9482a03e8c77acce8980fc5e7e61875e7dad2e7e7c446fce7bf7392e7bab1f1e759c6e4e73c13c8e6e91519
  | 7, 20 => 0xfd0886c5fd083858fcc17a59fc7f20f3fc699d43fc633d55fc518a16fc09642efbfa40a1fbd296bbfbc97687fbc118dffbb3eaeffbaa49f4fb87c272fb763187fb3a3c78fb3a3182fb2f7304faa06856fa7ade33fa77bd7cfa6b5027fa61d661fa0eb0fff9ff19d6f9deadd5f9bf4d9cf9be4f4df95044caf932cc7af90c0187f905cab7f8e4b3acf8bcbb00f88a6de2f8725ab5f855d03ff7cd0935f7b62550f7aedcd5f778a92bf771dbe4f75b0d17f75b0221f72cb833f71e0346f6819ca5f64ed59cf64e45d9f61b69a3f5edb246f5e3b8f1f5bee625f55246cef53b34cff5337584f52cd226f4a87c20f494a606f417d57ff3f55c56f3e928d1f3bf6d37
  | 7, 21 => 0xfff47b90ffd52eb8ff0e5f39ff0dc51dfe4105c2fe3e28e3fe0bbef5fdfcc605fddcd9e6fd8a04f0fd7efd8afd6d0455
  | 8, 0 => 0x11f56dd811f2fca411aa665d11a74fbc118dea88113e8acd1134d98b10cf47f7100673930fd78a7a0fccaf800fc3b1df0f3fa5900f0eb80d0ef1230d0ebf39420dcb36fc0d82bce40d3268a60c773f860c5d09e50c51f0e90c0d30c80bfe0a830bec28f30a7b81a90a79ceff0a6e173a0a39349c0a1fa6d609de22d109d68ccf09c00ece0977b66d08f35af2087c369e08556bab0833f08107db97c807c4f17b078c2302074f616d072f7f9a069910f8068a022605dedabf04dcbd2404d9263804c0635404763c4a0449746d03d0bed603b7b6530335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f011ae94c00ebb03300ddf2a300cfb35b00274461
  | 8, 1 => 0x2370a16a2337f35b22a83ace224ab559224177ba21746136213adaef211ed87820d53b2f20d44a15209f6777208272391f598dcd1f233dd11ec5cdd51e57e5a11e1b06c51dedaf2f1de624271d6cc1251d29cf891cf51ab41cca14431cb620801ca04a7d1c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51a8a871e1a7c3e521a69146e19adf713194af0fa19056fde18f6971718d249fc18734bb318180f4c1804c8c517beeb92179e92531795e89716d17ef2164c2c8e15ecdf7b15c9f8f415a1501f153db50e1526407d14e4c63813f2b34813e77ce413e03d4013b9b29913741cbf13172ba7127e0843120d0f3e1203cd3d12034bf4
  | 8, 2 => 0x351f28e734fd8f94343d60ba3415ef49340a2dc333c660013396ca933380ffa732f7a6263291bf9d326090e23229dfa7321af59831caa44b31a90883316461b03157935130f503c130ef0df92fc98a532efa42272ee480802ed9eb762ecb0af82eaf12402eab1e602e8161812e615bc42e5ad0f42e4d59812e47492a2de250752dc2dfc42d85324f2d0125432c07c3d52badc3472b7606152b61d0852b1fd4852b1385c82adb030f2a92cbe42a4383fa2a23fcd82a134ad929bd37e22946da27292cd5a028e43b1e28d33cda28a63d6f27b71d742770017726ce1b85263c19f4262af7ce2629e4ba2617efd5258b0893254a64ef25050bbd24582c8423c8f7f1
  | 8, 3 => 0x4747e7a84732c7a14729fcca4719203d46e7186a467d24f346710d20466ebc01465f8381462e36a1460f732745ec0c4145b2e2034553225e455186bb454ab35b44fac76444a1f9124464ac9d43dd747243b5b67d4328eb0143007ac44291700b4210a9cf416b83fa4129e34b4127055140fbaa5140bb7374404f1c0b404bf1993f6bf1183f2081f13ecda47d3ea9d6383e95daab3e8e344a3e70b6583d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13bef7fd43ac240543ab903833a93fdb63a5d6d8d39dce9fb39c31b743958a0f338e1339038b59803379bce5137839df33758d8c136703f8936650291360b263135d682b2356cfdb3
  | 8, 4 => 0x5d220a4f5cf92bd15c4f4d0e5c09abb45be9bf4c5b74ce775b642e405b5775db5b104e755abc8ed05ab1743c5a85d80d5a659f515a3189ca59f643b959966aca58afec9557897d185783654a57071c3856f6dacc56e4d51856c51a7056bc14ea5648323b55cccda355ca6f1f55b56957555817c95497707f547a381d52f4ce4052d9dbb352c743405288adbf5169f3c25091ad404fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ea4dd984e1ef0d14ddd2f934d8b8bdc4cca1e894c976bcf4c8e231b4c197ce34beff0934b8bd0864b68370a4b4e8ead4b035ec64a3e12424982a83a48812873485d335648262bfc47aeab8247aa8650
  | 8, 5 => 0x6c6fb5386c3fb0cc6c2af9786bdfc9916aad1ab56aa6156169dfd86269dfb63469a020e96992b6f7698745fb696c7d4d687c392f686b79bd67fd978d67f4ec4c67c38335679d2e7c670c27f966b339fd66a00faf66849277661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d01856452e4a9640b0b2163edca6b632cf8986310ce0162fb681962eab61a62d2117962d0a3806256236e623d59bb61ea5a3f61c4ca0961aab76f615fcb71611f4c9560de9ed75fe8db155faa0f485f9ce01e5f7d37875f0070025ee1b02f5ed814615ec4e5225e7a70745e76f40d5e48a0085e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d2f97c5
  | 8, 6 => 0x7d7af2fe7cd1c3137c5139427c0430ef7be224367be06ce07b7072c07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a72d5957a4a86af79eed83c79eac4a4796de2c779413ee278a39994789c2ad6781bbe88775fe21d7703944876f5200b76ce8273769239d87656ba3b7610422375ae762f75a33844757c98e9757993917546e97a7506df3b74c2d76b74c128e374755ecb744b2fc67433b9e77432ac4a73f5bfea73f2d57473effae773d6544573c806ee739aba4d72f0848b723112c2716e180b70c409cc709007b36ff842d26fe72bac6fe334a96efb5b9c6def1a866ddf9bf86ddf391b6db13d6a6ce1db266ccba2d86c9dac1a
  | 8, 7 => 0x8e1fc5208dbb17a38d8d8c8c8d2efb318cf9d90f8bf9ac1f8bd5dd3d8b44b64e8af104c38abc432d8a59084f8a31c075898adeb0891d8b73890870db887fc3178836d17687d44ae6879fc4ff878f7c00878bfb77873abcfc86fa61e7869920c38679d8ee863e8dca85e9baae85e7037d85618e77851b079685096e7584a4eb0984833e2e84554d6183f51b858379858d82b4986e82a84b2782912c538245fc6c81cb3c7181a96b4a81825f16815d8ac980f8674380f84f0980bf2f29808616c380761e008059a252801f52e97fdacc907fd7e9037fd0a08c7f8cb91c7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7ddf8e827dbe6738
  | 8, 8 => 0xa11191f4a0cdf1f5a02f27bea01ea369a011c4b79fe86e8d9fdffdca9f7083209f665d639ea809f79e8f3b319e7fde839e6b37349e6932b89e3da5289ddc40279d99e6009d88b8ae9d629d089d5b548d9d4346a79cc887c49c702a6a9c2db8489b2729919ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f98a02c33988a940b9856c76d98258e84980b9786973ed5bb971b78fa96bfd52d95f6170295beaa3695a5e4029575775e94228548940691dd93ef512a936e5d7d92e0a5cc92b76c1d925f47ca92271bc392251e76916cbbed913ca0a890bdf75290bb5efa904481bd9016997d8ffe28cd8f7e85b78ed83cbc8eb3789d
  | 8, 9 => 0xb7304f88b6e81122b6b87180b5f3d32ab4be817fb398956eb359fd8cb3491b5db2eae545b288bb04b1bc45b3b1b9b89cb12b8a76b07988ffafe6373aafb0ccd5afa9f389afa28bfeaf22ab5cae7733f6ae54042aae13f666adeac070ad3efc7bad2cf3eaacc76628ac98ce43ac905a35ac857047ac0707d9ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55aaab0016aaaa1b96a9dcb0daa9950cc8a94a8339a8ba9feaa87d0737a854886da850758ba8249728a7d6ccb2a7a34756a787170ba77df1eca7325707a6c36e48a69ea38aa641cd3da5979a20a575175ba54897d8a4219285a390573ea2dc573ea2856c09a23e0734a22ad984a1227608
  | 8, 10 => 0xcaada87dcaa8a944c93813c2c926dd4dc8e4a6bbc88e04d1c7b2b977c66be3ffc5d12534c5abd254c4fea445c4c3a943c423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc267a10bc23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c0c0db85c05ae385c01f313fbffa6377bf932072bf6f06c6bf043721be91cc00be46a967be3cff8dbe33af47be137c31bdadf2e6bd65de7abd29a123bd248dbdbceb6dddbcb2b5c1bc61b383bbe65413bb8c1028bb8c03afbb83bc3dbb73ec4ebaf6b536bac7e909ba856dffba7e2584ba705dd3ba6412eaba5dd02cb94a71c2b917cd8fb91526ddb8d96746b8a6039ab87c35b6b7f3667ab7df36a2b777c4cf
  | 8, 11 => 0xdf333469deea97d0ded08536de2370f6de19c3cdddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db78bcafdb22e5a3db1f1e4fdb1011a3daa5403eda67c8b7da3e4308da3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d85ec19bd83ae811d76b586dd7575791d744e4e4d7202886d6d9413cd6c7618ad5a17579d5785759d54d50f2d4e71ac7d4950c5cd4029aa7d3cc1155d39d0fdcd3803890d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd2cc32a8d292fa8ed0cad57ccfece1f4cfe6e6c3cfa4cb5dcf7e006acf476480cd75390ecd3d5fe9cd087d4bccaea0ebcbf8a2e1cbc2a3a1cb9ed109cb56e80ccaea6e3dcacc134f
  | 8, 12 => 0xef602a22ef56e089ef463ff4eee74714ee9ef714ee43f5cfed85d66ced4cb68ced407379ec02065ceb9a0147eb937f53eb6e52dfea37daa7e9c11186e991ac6fe98d012ee98519f3e95cc9d1e955a311e93f53c7e90c618ae85b1d81e8509b6ce816f027e815afe5e7f91fd6e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6dbec66e6838adee682d354e646e807e5b9d19ce5b3348ae54a75efe548998ee5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae3008e4ce2b31bb3e2699555e1daa23be1b418c1e145aa89e1222899e052c65fe02ff8c6dffc3c88dff6d8e6dfdbee33dfb9ecf3df995cf2df7e4a35df752a01df632782df40a40b
  | 8, 13 => 0xff42f187ff1600c5fea82cddfe1aa226fe02d276fdcbb131fdae81a5fd6e0111fcfd74c7fc959272fc481500fbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb615ed6fb4c7a98fb443382fb1df33cfae06f9dfad91c3efa8ae9a3fa3b72c5fa21c40afa15893bf9cf5244f9305a69f886cad6f7705476f70383bcf6b1a46cf65a6128f5fca222f5d284e5f50052a3f4a87c20f43ab31cf3481209f2d80fa1f2d2750bf2721ab8f1ef38d0f1a19d78f1551f9cf11ca230f0fd7c3cf0ca0198f0c94cbfef8f5aa1
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb4be817fb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae803527297be7163e6aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaffaaffaa0000ff00ff00ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00f000ff000000f000f000f0000000fcfcfcfcfcfcccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaff00ff00ff00ff00f0f0f0f0f0f00000f0f0f0f0f0f00000cccc8888cccc88888888888888888888
  | 0, 1 => 0xaaaaaaaaaaaaaaaa0000000000000000f000f000f0000000f000f000f0000000fff0f0f0fff000000000000000000000ccccccccccccccccccccccccccccccccffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ff00ff00ff00ff00ff00ff00ff00ff00fffff0f0ffff0000f0f0f0f0f0f00000
  | 0, 2 => 0x33333333333333333333333333333333fffff0f0ffff00000000000000000000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffff00f000ff00f000ff00f000ff00f000f0f0f0f0f0f00000000000000000000088888888888888888888888888888888eeeeaaaaeeeeaaaa0000000000000000
  | 0, 3 => 0xff00fa00ff00aa00ff00fa00ff00aa00ff00ff00ff000000ff00ff00ff000000fffff0f0ffff0000f000f000f0000000cccc8888cccc8888cccc8888cccc8888ffffffffffff00000000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffffffff0000000000000000ff00f000ff000000ff00f000ff000000
  | 0, 4 => 0xffaaf0a0ffaa0000ff00f000ff00000055555555555555555555555555555555ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00f000f000f0000000ccccc8c8cccc8888ccccc8c8cccc88880f0f0f0f0f0fffff0f0f0f0f0f0ffffffffff0f0fffff0f00000000000000000f0f0f0f0f0f00000f0f0f000f0f00000
  | 0, 5 => 0xcccccccccccccccc8888888888888888fcfcf0f0fcfc00000000000000000000ffffaaaaffffaaaa000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0000555500005555fffffffffffffffffffff0f0ffff0000fffff0f0ffff0000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000
  | 0, 6 => 0xfcfcf0f0fcfc0000f0f0f0f0f0f00000ffff3333ffff33330000000000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaccccc8c8ccccc8c8ccccc8c8ccccc8c8f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00000000000000000000ff0fff00ffffff00ff0fff00ffffffff00f000ff00f000f000f000f000f000
  | 0, 7 => 0xfc00f000fc000000fc00f000fc000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafff0f0f0fff00000fff0f0f0fff00000f000f000f000f000f000f000f000f000fffffafaffffaaaa0000000000000000aaaaa8a8aaaa8888aaaaa8a8aaaa8888333377773333777733337777333377770f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xffffa0a0ffff00000000000000000000fff0f0f0fff0f0f00000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000eeeeeeeeeeeeeeee0000000000000000f0f0f0f0f0f08080f0f0f0f0f0f08080fffffcfcffffcccc0000000000000000fffff0f0ffff0000ff00f000ff000000ffffaaaaffff00000000000000000000
  | 0, 9 => 0xf0f0000ffffffffffffffffffffffaaaaaaffaaaaaa0000000000000000aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000fffffafafffffafa0000000000000000f0f0f0f0f0f00000f000f000f0000000ffff00ffffff00ff000000000000000000000f0f00000f0fffffffffffffffff
  | 0, 10 => 0xfffff0f0ffff0000fffff000ffff0000fff0fff0fff0fff00000000000000000fffffff0ffffff000000000000000000ffffffff00000000ffffffff00000000f0f00000f0f00000f0f00000f0f00000cc888888cc888888cc888888cc888888fcfcf0f0fcfcf0f00000000000000000ffffa0a0ffffa0a00000000000000000
  | 0, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ff00fa00ff00fa00ff00fa00ff00fa00f0f0f0f0f0f0f000f0f0f0f0f0f0f000ff00ff00ff00ff00ff00f000ff000000fff0fff0fff0ff00000000000000000000ff0fff00ff0fff00ff0fff00ff0ffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000
  | 0, 12 => 0xeeee0000eeee0000eeee0000eeee0000f0f0f0f000000000f0f0f0f000000000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fc00fc00fc00fc00fc00fc00fc00fc00ffff0000ff000000ffff0000ff000000fffff3f3ffff0000fffff3f3ffff0000
  | 0, 13 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f0000000ffff0000ffff0000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffff00000f0f0000ffff00000f0f0000ffffffffffffffffff000000000000000000ff00ff00ff00ff00ff00ff00ff000000
  | 0, 14 => 0xffffffff00000000f0f0f0f000000000fff0fff0fff0fff0fff0fff0fff0fff0fffffafaffff0000fffffafaffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaafff0fff0fff0fff0f000f000f000f000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 15 => 0xffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffff0000cccc0000ffff0000cccc0000fffffafaffffaaaafffffafaffffaaaa0ff00ff00ff00ff00ff00ff00ff00ff0fff0fff0fff0ff00fff0fff0fff0ff00000000000000ffff000000000000fffffffffffff0f00000fffffffff0f00000
  | 1, 0 => 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffff8f8ffff0000fffff8f8ffff0000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffffffffcccc00000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff00000000ffffffff00000000ffffffff00ff00ff00ff00ffffffffffffffffff
  | 1, 1 => 0xaa55aa55aa55aa55aa55aa55aa55aa55fcfcfcfcfcfccccc0000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffffffaaaa0000000000000000ffffffffffffffffc0c0c0c0c0c00000ffff00ffffff00ffffff00ffffff00ff0fff0fff0fff0fff0fff0fff0fff0fffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 1, 2 => 0xffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ff88ff88ff88ff88ff88ff88ff88ff88fffff0f0ffff0000fff0f0f0ff0000000f0f0f0f0f0f0f0fffffffffffffffffffff0000ffff0000ffff000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa88881111111111111111ffffffffffffffff
  | 1, 3 => 0xfffff000ffff0000fffff000ffff0000ff00aa00ff00aa00ff00aa00ff00aa00000f000f000f000ffffffffffffffffffcccfcccfcccccccfcccfcccfcccccccffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888000000000000ffffffffffffffffffffffff0000ffff00000000ffff0000ffff
  | 1, 4 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffff00ff00ff00ff00ffaaffaaffaaffaaff88ff88ff88ff88fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafa00ff00ff00ff00ffff00ff00ff00ff0000ff00f000ff000000ff00f000ff0000
  | 1, 5 => 0xffffffffffff0000f0f0f0f0f0f00000faaafaaafaaaaaaafaaafaaafaaaaaaaf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ffffff00ff00ff00ffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c000005555000055550000555500005555
  | 1, 6 => 0xfffff0ffffff0000fffff0ffffff0000ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88fc00fc00fc00fc00f000f000f000f000cccc0000cccc0000cccc0000cccc0000fcfcf0f0fcfc0000fcfcf0f0fcfc0000
  | 1, 7 => 0xfcf0fcf0fcf0fcf00000000000000000ffff8888ffff8888ffff8888ffff8888fffffff0ffffff00fffffff0ffffff000000000000000000fffff0f0ffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffaaffaa00000000ff00ff0000000000ffaa0000ffaa0000ff000000ff000000fcfcfcfcfcfcfcfc0000000000000000
  | 1, 8 => 0xffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000ff00ff00ff00aa00ff00ff00ff00aa00fffff0f000000000fffff0f000000000fffffcfcffffccccfffffcfcffffccccccccc0c0cccc0000ccccc0c0cccc0000fffffffffffffffff000f000f000f0003333333333333333ffffffffffffffff
  | 1, 9 => 0xffff0000ffff0000ffffffffffffffff0f0f00000f0f00000f0f00000f0f0000ff00fc00ff00cc00ff00fc00ff00cc0000ff00ff00ff000000ff00ff00ff00000000ff000000ff000000ff000000ff00cccc3333cccc3333cccc3333cccc3333fafafafafafaaaaafafafafafafaaaaaa0a0a0a0a0a00000a0a0a0a0a0a00000
  | 1, 10 => 0xaaaaaaaaaaaaaaaa5555555555555555ffffa0a0ffff0000ffffa0a0ffff0000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffff0f0ffff0000ffffffffffff0000ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffcccccccccccccccceeaaeeaaeeaaeeaa0000000000000000
  | 1, 11 => 0xcccc0000cccc0000cccc0000cccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefff0fff000000000fff0fff000000000a8a8a8a8a8a88888a8a8a8a8a8a888883c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0ffffff0a0ffff0000fffff0a0ffff0000
  | 1, 12 => 0xc0c0c0c0c0c00000c0c0c0c0c0c00000ffffffff00000000f000f00000000000ffff0000ffff0000f0000000f0000000fffff8f8ffff8888fffff8f8ffff8888fffaf0f0ffaa0000fffaf0f0ffaa0000ffffffffffff0000ff00ff00ff0000000000000000000000ffffffffffff0000ffff3333ffff3333ffff3333ffff3333
  | 1, 13 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffaaf0a0ffaa0000ffaaf0a0ffaa0000cccccccccccc8888cccccccccccc8888fffff0f0ffff0000ffff0000ffff0000ffffffffffff8888ffffffffffff8888fffffffffffffffff0f0f0f0f0f00000fcfcfcfcfcfcccccfcfcfcfcfcfccccc
  | 1, 14 => 0xffff0000ffff0000000000000000ffffc0c0ffff0000ffffc0c0ffff0000ffaaffaaffaaffaa0000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ff00ff0fff00ffffff00ff0fff00ffffffcc0000ffcc0000ffcc0000ffcc0000f0a0f0a0f0a0f0a0f000f000f000f000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 15 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff0000ff00ff00ff00ffffffffffffff0000f000f000f0000000cc88cc88cc88cc888888888888888888ffffffffffffffff000000000000ffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc333333333333333333333333333333337777777777777777
  | 2, 0 => 0xffffffff00000000ff00ff0000000000cccc0000cccc000000000000000000003333333333333333cccccccccccccccc99999999999999999999999999999999fffffffffffff0f00000000000000000fffff0f0ffff8080fffff0f0ffff8080fffff0f0fffff0f0ffff0000ffff0000f0a0f0a0f0a00000f0a0f0a0f0a00000
  | 2, 1 => 0x33cc33cc33cc33cc33cc33cc33cc33ccffa0ffa0ffa0ffa00000000000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffff0000ffffff00ffff0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffaa00ffffaa00ffffaa00ffffaa00fcfc0000fcfc0000f0f00000f0f00000
  | 2, 2 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffaaffaaffaaffaaf000f000f000f000f8f8f8f8f8f80000f8f8f8f8f8f80000f8f8f8f8f8f88888f8f8f8f8f8f88888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffc00fc00fc00cc00fc00fc00fc00cc00fff0fff0fff00000fff0fff0fff00000ffff0000ffff0000cccc0000cccc0000
  | 2, 3 => 0x55555555555555557777777777777777fffff000fffff000fffff000fffff000fffffffffffffffff000f000f0000000ff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff0fff0fff0fff0fffff00ff00ff00ffffff00ff00ff00fffff0f0f0f000000000f000f00000000000ffffffffffffffff00000f0f0000ffff
  | 2, 4 => 0xf0f00000f0f00000f0f00000f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffffffffffffffffffff0f0ffff0000ff00ff00ff00ff00aa00aa00aa00aa00ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00f000ff00ff00ff00f000ff000000ff0000000000000000000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 2, 5 => 0xffffffffffffccccffffffffffffccccfcfcfcfc00000000fcfcfcfc00000000ffffffffffffaaaaffffffffffffaaaaffffffffff000000ffffffffff000000ffffffff0f0f0f0fffffffff0f0f0f0f00ff000000ff000000ff000000ff0000aaaa5555aaaa5555aaaa5555aaaa5555a8a8a8a8a8a8a8a88888888888888888
  | 2, 6 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaf8f8f8f800000000f8f8f8f800000000afafafafafafafaf0000000000000000fafafafafafa0000fafafafafafa0000ffffffff88888888ffffffff8888888833333333333333332222222222222222ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa0000000000000000
  | 2, 7 => 0xfff0fff0fff0fffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffffffff0a0a0a0affffffff0a0a0a0afafafafa00000000fafafafa00000000ffffffffffff0000ffffffff00000000f0f0f0f080808080f0f0f0f080808080ffffffffcccc8888ffffffffcccc8888
  | 2, 8 => 0xcccccccccccccccccccc8888cccc8888ffffffff0f0f0f0fffffffff00000000ffffffffccccccccffffffffcccccccccccccccccccc0000cccccccccccc0000ff33ff33ff33ff330000000000000000ffaaffaa00000000ffaaffaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0
  | 2, 9 => 0xf0f0f0f0f0000000f0f0f0f0f0000000000000000f0fffff000000000f0fffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0caaaa0000aaaa0000aaaa0000aaaa0000ffffff00ffffff00ffffff00ffffff00ff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffff3300330033003300
  | 2, 10 => 0xf0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505f0f0f0f0a0a00000f0f0f0f0a0a00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffffff0000ffff0000ffffffffffffffff0000cccc0000cccc000000003333ffff000000003333ffff
  | 2, 11 => 0x33ff33ff33ff33ff33ff33ff33ff33ffaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffffffff0c0c0c0cffffffff0c0c0c0c0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fccffccffccffccff000000000000000000007777000077770000777700007777f0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 12 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff11111111111111113f3f3f3f3f3f3f3f0000000000000000c0c0c0c0c0c0c0c0ffffffffffffffff000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfc11111111111111111111111111111111fe00fe00fe00fe00fe00fe00fe00fe00
  | 2, 13 => 0xfcccfcccfcccfcccfcccfcccfcccfcccdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaa000000000000ffff00000000ffffffff0fff0fff0fff0fff0000000000000000ffffccccffffccccffffccccffffccccf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030
  | 2, 14 => 0xffffffffffffffffc8c8c8c8c8c8c8c8fefefefefefefefe00000000000000000000ffff000000000000ffff00000000ccccccccccccccccc8c8c8c8c8c8c8c80f0f0f0f0f0f00000f0f0f0f0f0f000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ffffffffffffff00ffffffffffffff00
  | 2, 15 => 0xffffffffffffffff000f000f000f000f00003333000033330000333300003333f030f030f030f030f030f030f030f03000000000000000005555555555555555ffffffffffaaffaa000000000000000000000000f0f0f0f000000000f0f0f0f00000fcfc0000fcfc0000fcfc0000fcfc07070707070707070707070707070707
  | 3, 0 => 0xcccccccccccccccccccccccc88888888fffff0f0ffff0000f0f0f0f000000000ffffffffcccc0000ffffffffcccc0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0cccccccccccccccccc88cc88cc88cc88ffffffffffffffffffffffff00000000ffffffff0f000f00ffffffff0f000f00ff0aff0aff0aff0aff0aff0aff0aff0a
  | 3, 1 => 0xffffff0000000000ffffffff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffff000f000fffffffff000f000fffaaffaaffaa0000ffaaffaaffaa000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00fff0f0f0ff000000fff0f0f0ff000000
  | 3, 2 => 0x33330000333300003333000033330000ffffffff03030303ffffffff03030303c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffeeeeffffeeee0000000000000000ffffffffeeeeeeee0000000000000000ffff0055ffff0055ffff0055ffff0055000000000000000033333333333333330000000000000000ffffaaaaffffaaaa
  | 3, 3 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000000000007777777777777777ffffffffff00ff00ffffffffff00ff00f0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccc88888888cccccccc888888888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c55555555555555554444444444444444f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0
  | 3, 4 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f000000000ffffffff000000000000ffff0000ffff0000ff000000ff00ffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00cc00000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffffffffffffffffffffff0000
  | 3, 5 => 0xfffafffafffafffa0000000000000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaff00ff00ff00ff00fc00fc00fc00fc00333322223333222233332222333322220000fff00000fff00000fff00000fff03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0a0a0a0a0a0a0a0a0000000000000000ffaaffaaffaaffaa
  | 3, 6 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000ffffffff0f0f0000ffffffff0f0f0000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffff00000000ffffffffffff0000ffff0303ffff0303ffff0303ffff0303
  | 3, 7 => 0x8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff00ccffff00ccffff00ccffff00ccffffffffaaaa0000ffffffffaaaa000033223322332233223322332233223322afafafafafafafafafafafafafafafaf
  | 3, 8 => 0xecececececececec0000000000000000aa00aa00aa00aa00fffffffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0a0affff0a0affff0a0affff0a0affffffffffffffff5050505050505050ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc00f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
  | 3, 9 => 0xff33ff3300000000ff33ff3300000000000000000000000055ff55ff55ff55ffffffffffffffffffc000c000c000c000ffeeffeeffeeffee0000000000000000f0f0f0f0f0f00000f0f0f0f000000000fffffffffffff0f0fffffffffffff0f0fffffffff0f0f0f0fffffffff0f0f0f088aa88aa88aa88aa88aa88aa88aa88aa
  | 3, 10 => 0xffffffff00000000f0f0f0f0f0fff0ff00000000f0fff0ff0000000000000000fafafafa00000000fafafafa00330033003300330033003300330033fcfcfcfcfcfcfcfccccccccccccccccc00000000ffffffff00000000ff00ff000055005500550055fffffffffffffffffffffffffff0fff00000000000000000
  | 3, 11 => 0xbbaabbaabbaabbaabbaabbaabbaabbaaf0f0f0f0c0c00000f0f0f0f0c0c00000ffffffffffffffff0000ff000000ff00ff330000ff330000ff330000ff330000ffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fcccccc88cccccc88cccccc88cccccc8833773377337733773377337733773377
  | 3, 12 => 0x303030303030303ffffffffffffffff00000000ffaaffaa00000000ffaaffaaccccddddccccddddccccddddccccdddd0000000000000000fff0fff0fff0fff000770077007700770077007700770077000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0ffff000fffff000fffff000fffff000f
  | 3, 13 => 0xfffffff0fffffff000000000000000008888888888888888ffffffffffffffffcccccccccc88cc88cccccccccc88cc88ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000005555ffff000000005555fffffffffffffffffffff0c0f0c0f0c0f0c0ccccccccccccccccdddddddddddddddd
  | 3, 14 => 0x777777770000000077777777ffffffffffffffff0055005500550055ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffff05050505ffffffff05050505ffffffff00000000ffffffff00ff00fff0a0f0a000000000f0a0f0a000000000ff00ff00ff00ff00ff00f000ff00f000
  | 3, 15 => 0xffffffffffffffff00000f0f00000f0fffff0000fffff0f0ffff0000fffff0f0005500550055005500ff00ff00ff00fffff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffffffffffffffa00fa00fa00fa00fcfcfcfcfcfc0000fcfcfcfcfcfc0000000f000f000f000f000f000f000f000f
  | 4, 0 => 0xfffffffffcfcfcfc0000000000000000ffffffff33330000ffffffff33330000ffffffff00000000ffffffff0f0f0f0fffffffffffffffff0000555500005555ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0f
  | 4, 1 => 0xffffffff55550000ffffffff55550000fafaf0f0aaaa0000fafaf0f0aaaa000054545454545454545454545454545454ffffffff00ff0000ffffffff00ff000000000000000000000f0f0f0f0f0f0f0ff3f3f3f300000000f3f3f3f300000000fffcfffcfffcfffc0000000000000000ccddccddccddccddccddccddccddccdd
  | 4, 2 => 0xffff0000ffffff00ff00ff00ff00fa00fa00fa00fa00ababababababababababababababababffffffffaaaaaaaaffffffffaaaaaaaaccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc00000000000000003f3f3f3f3f3f3f3ff000f000f000f000ffffffffffffffff
  | 4, 3 => 0xeeeeeeeeeeeeeeee0055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffff00ff00ff00ff00ff00ff00f000f000eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffff0303030303030303ffffffff00550055ffffffff00550055
  | 4, 4 => 0xffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f8f8f8f888888888f8f8f8f888888888aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff03ff03ff03ff03ff03ff03ff03ff03faaafaaafaaafaaafaaafaaafaaafaaa
  | 4, 5 => 0xfcfcf0f0cccc0000fcfcf0f0cccc0000aaffaaffaaffaaff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000fffff0f0fffff0f0
  | 4, 6 => 0xcccccccccc00cc00cccccccccc00cc00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000000000000000f0f0000000000000f0f0
  | 4, 7 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 4, 8 => 0x333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffcccccccccccccccccccc55555555555555550000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000000000555555550000000055555555
  | 4, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffff00000000ffffffffffffffffffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 4, 10 => 0xf000f000f000f0000000000000000000ffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 4, 11 => 0xffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 4, 12 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00ee00ee00ee00ee00ee00ee00ee00ee00ffffff00ffffff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0
  | 4, 13 => 0xfffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00ffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000
  | 4, 14 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaa
  | 4, 15 => 0x50505050505050505050505050505050ffffffff00ff00ffffffffff00ff00ff55005500550055005500550055005500ffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ff
  | 5, 0 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f000f000f0f0f0f0f000f000ffffffff33333333ffffffff33333333ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 5, 1 => 0xcc00cc00cc00cc000000000000000000ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00c000c000c000c000c000c000c000c000fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000ff00ff00f000f000ff00ff00f000f000fafafafafafafafaaaaaaaaaaaaaaaaa
  | 5, 2 => 0xc0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000cccccccccccccccccccccccc00000000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0
  | 5, 3 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffcccccccc0000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffaaff00ffaaff00ffaaff00ffaaff00
  | 5, 4 => 0xffffffffffffffffffffffffcccccccccccccccccccccccccc00cc00cc00cc00ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x70180030140400cc02004003
  | 4, 0, 0 => 0x8010300b40140c00c12402401044104024010000f40380c00c0d401c060300b40280201800402408010034
  | 5, 0, 0 => 0x7806030030594180040c00c16509424030030494090041c00c1950240108c0306540903003088215050180040c00d4090800c00c15507c010300306541e0041c00c195024060740c00d4090041c00c1b50601a030030654180180305c165024010100305541404c01030035
  | 5, 0, 1 => 0x2401030030b5401030030c4195004300300306542a024060bc0f507801030030b54090040c00c2e502401030030414090041c00c2d5028090180003d401030030b0215060060300306d42b024010300350240100c1708542a0a40c00c28509c06030030654090040c098215
  | 5, 0, 2 => 0xf43c030030654090040c00c3b502809018110414180180c0e81950240100c39065418030030e016502401070260654090040300019502437030030654130040c00c2150241c00c220654090040305c36502401030350654090043400c1950a833030030c9406030030c4165
  | 5, 0, 3 => 0x7801030030594130040c00c1b5050090041c00d4090040c00c46507806070450654090040c0982d50a8090181111140910c1c00c19506006030031094410180c00c3250240c00c220b541e0180c00c405004050300306543f0040c00c195024010f811065401070030b0195
  | 5, 0, 4 => 0x24010300313942a024061344c5060010300306d4090040c00c4b50944a030030c941e0181c00c1b50040c00c2c0b54130040c00c19502401030030594090040305c2d500801030030554090040c00c49502830030030a144802401030035094090042f03d4090040c00c475
  | 5, 0, 5 => 0x240103026059454094020180050f40e0300306541814c0c00c16502401148030654250240104444513c180180c00d413030030881950240c00c220594090040c13415502401030030354090040c00c51502401030031414180040c00c19513c090040c00d40a008060300b5
  | 5, 0, 6 => 0x4c0100c17065418030030881950040c00c2c1254250380c00c5b502401030030854090040305c16501c060300305540103003168195024590300305941e0040c00c21516001030030654570cc0c00c3250a83c0300315940a0f00c00c46504c01030260654180180c00c555
  | 5, 0, 7 => 0x180040305c19517801030030654090040c00c36502408030030494090041c114195024010300b03d425024011344c506006030260594180040c09819502401030031014091280c00c1550605d030030654090200c00c2851700603003059401030030b0165
  | 6, 0, 0 => 0x246b030031a81960941e0180c00c696094680180c00c1b60240119c0c00c19609409018660bc0f60280901803000196150250186500c196024011900c00c196024630040c00c196094620040c00c1960a8090180c00c446028130180c00c216184090040c00c196180090180305c1960941e0040c00c19617c090040c00c1b6
  | 6, 0, 1 => 0x50090040c00c156150251c83c03003602401030031a81960a809018030bc196094660cc0c00c326094090040c00c1961c4090040c00c1960a8091c00c00c286094090040c1bc0361b8661b40c00c19617c1e0040c00c196050090180c00c6a602809018030e41960240100c171b019602401030030642d6028090181c098196
  | 6, 0, 2 => 0x947a0380c00c19617c090040c00c19604c06030031e41961e0090180c00c2d60a806030030b0196094770a40c00c2860a8760f00c00c1961d4090180305c19615025024061d02f602406030031a8166094070180c00c1961cc1e0180c00c1b6150090040c00c2d60040c00c2c1b01960a8090180305c1960246e03003088196
  | 6, 0, 3 => 0x1502503003208326000090041c00c19502806070030b0196094090184d2044c61b8010f00c00c19620054094330300360947f0047e00c1961f4090040c00c1961f0090040c00c1960a8090040c00c1b60a80914c0c098196094091280c00c196150250a40c09828615025030031ec1960246e0040c0981961d406030030b0196
  | 6, 0, 4 => 0x94090040c00c2d60246e0040305c1960502a02406030036094090040c2201960a8091ac0c00c196050090040c00c6c6150250c00c00c286060060300321c1960a8092180c00c1960a81e0040c00c196028090183e044196214092100c00c196024661900c00c2860941e0180c00c836078060300306c156024130040c00c196
  | 6, 0, 5 => 0x28090180c0982d60a853030030b0196150250240c234196094090040400c1960a8130180c00c196094090040c00c8c6150250cc0c098326094090040c22c0360a80914c0305c196028250a40c00c28606006030031a81961b801030030b0196228090040c00c196150250a40305c28615025030032245660507502406030036
  | 6, 0, 6 => 0x7806030031b01b6028130180c00c1b6024060040c00c166248090040c00c1960a8090180c00c5660500a024060700360941e0180c2441962405409409018116150250180c23c196028090180c00c46609409030030881b60f4090040c00c1961503c030031b05660941e030030e01b6094090040c00c8e604c6614c0c00c196
  | 6, 0, 7 => 0x2825024060bc0f615025008060300b6024771900c00c2862642507806030036024180180c00c166150090180c00c98604c060040c00c196094090040c0981b60941e030030881960a8970180c258196024180040c00c196024010301c00c1960a8950180c00c196028090041c00c196250090180c00c19624c5409429030036
  | 6, 0, 8 => 0x94092700100c1960a8090180c00c9b6028090180c00c166028090180305c2d60a8090180c00c9a6028020180c00c15609409030030881960941e0040c098196028090180c00c496050091b801030036028250cc0c00c326150250cc0305c326150250182f0b00f60941e1740c00c1961200a0240603003602809030030e0216
  | 6, 0, 9 => 0xa80914c0c00c1660240c00c381a8196094090040c098196094090186604444617c0903003088196024060200c00c19627c090040c00c1960249e0040c00c196094090040c00c5b6274540943c030036000090040c00c2d513c2a0240603003602806030030b02d6028130180c00c196094091640c00c1b60502a02453030036
  | 6, 0, 10 => 0x94090040c00c446298090040c00c196294090040c00c15615025290061344c60943c0300320456609401030030b01b617c090040c09819628c090040c00c1960a806030260b0196288090040c00c196028090180c00c4b61502528406030036094090040305c1b60a8090180c00c5560a8090182605c1960a80603003280196
  | 6, 0, 11 => 0x94090040305c19609409004030bc196024662b00c00c15609406030032ac1b6024010300306416615025188aa2201960941e0680c00c1962a4090040c00c19615c090cc0c00c196028090180c00c4e60786e0180c00c1b602401030032a01960a80929c0c00c1961500201864030036060060040c00c1960941e0040305c196
  | 6, 0, 12 => 0xa80600c170b0196150130040c00c196150252d0b3258196150252c80c00c28602401030b100c1b6024b00040c00c196028180180c00c19609401030030b01960a8090300308819615025018290304d6094092bc0c00c28602406030031e4216094092b801030196028090040c00c2d6150252b40c00c196028710f00c00c196
  | 6, 0, 13 => 0x1d409030030e01960a8090180c09816607801030b100c196028090180c00c5160a8090040c0981960a81814c0c00c1960a809030030e019617c01030030b01961e0130180c00c196028090180c00c5062dc06030030b01960502a024060302660a8091740c00c19617c090040305c1962d8090040c00c1960a8090180c2d40f6
  | 6, 0, 14 => 0x30054094090184d60a8020180c00c196150250f00c00cbf62f8090040c00c1962f4180180c00c1960a8bc0240603003602401030b100c1962ec090040c00c19605025078010300360940910c0c00c19609409018661344c628c660f00c00c1962e8b90180c00c1960a8090180c00cb86150250f00c00c4661cc090040c114196
  | 6, 0, 15 => 0x24010300331c19602401030033181960a8090040305c196094090040c00c166150250a4330300360a8092d00c00c1960600603003064166028090180c1341560502a0240600c176094c50040c00c1963101314c0c00c196050250240103003630c09018c200c1960a809018c103003602809070030e01960a8091640c00c196
  | 6, 1, 0 => 0x940903026088196028090185200c19622801030030b01960a8090680c00c1960a85c0180c00c1960246614c0c00c2160a801030030b01960282502406044446094130040c00c1960a8090180c00c216094090040c00c6960505f0240103003615009018ca00c196094093240c3201960a8090180305c1660502a0180c00c2c6
  | 6, 1, 1 => 0xa809018b300c196094950040c00c1960a8180180c0981960a809030033381961b8010380c00c19617c130040c00c196150250f00c00c566028130180c098196094090040c00c566094680040c00c1960a8cd0180c00c19609401030033301961cc090040c00c1b6024010300332c19615025018110b04460a806030030b0166
  | 6, 1, 2 => 0xa8093540c35019602806030031681960281e0180c00c216028580180c00c196050d30240603003615009018640304d615029030031b02861cc1e0040c00c1960941e0180c00c1b6094d20040c00c1960a809018d100c4c6024060040c00c2161cc090041c00c196094970040c2581961502502406044d0633c090040c00c196
  | 6, 1, 3 => 0x502a02401030036094090040c00c9b6150250cc0c3680360940900c170881961cc090040c00c196028090cc0c00c156024010300333819602401030030540f6150093640c00c196094090040c00c9a61d4093540c35019617c1e0180c00c1b6360092d00c00c1960a8060a40c00c1961502502406030d76358090040c00c196
  | 6, 1, 4 => 0x2406070031e41960a8090040c00c166000090040c00c1650a809018de044196094180040c00c196028130180305c1960940c00c220b0196374a30f00c00c19602401030c200c196094090040c00c83602806030030b0496024010300306c156094090040c370196150250240336c196028090180c00c216150250242f0e00f6
  | 6, 1, 5 => 0x15033030031b0326390090180c00c19638c090180c00c19609401030260b0196094e20180c00c3260780103003064156028090180c00c406384250240103003602809030030e02d6000130040c00c195150090182f1b00f6094090042605c196380090040c00c1960a8180180305c196094180180c00c166024010300337c196
  | 6, 1, 6 => 0xa8090180c1341963a8090181c00c1960942903003204286028090181c1141960240c2c403088196024012c403044196028090180c02c0f60240103003064156150250184d0b04c60a809030260e01961500919033030036094093a40c00c12602825024061344c6094093a0e700c196094660f00c00c56602406398e5030036
  | 6, 1, 7 => 0x150b93c40c00c19630c180180c00c1960285e0180c00c19615025024063c04d6024ef0040c00c19602401030b1098196024013440c00c156150250a40c3b80363b4090180c00c196028090180c00c366050250240c00c22609409004ec00c19602401030031b01b60240103003064216094090040c2441963ac090040c00c196
  | 6, 1, 8 => 0xa8090182300c1963d8090040c00c1960502a060060300360a8090180c00cf5615025024f400c196094090040c2d40f60500a04c060300360940100c170b01963cc06030031a81963c8090040c00c19626425024010300360a81f0180c00c1960a8090180c00c1b6150090040c00c216028090040c00c1661cc090040c00c2d6
  | 6, 1, 9 => 0xa81e0180c00c1960a8180180c00c1660246614c1c00c196150250240600cf96000180180c00c1650a8090181c00c1960a8a50180c00c326024080040c00c1960a8180040c00c19615025024063e00f60240103003064f76000180040c00c1951e0090180c00c216050250240103026607801030031b0196028130040c00c196
  | 6, 1, 10 => 0x2406030031e42d60a8093fcaa00c1960a8090180c1bc0360943303003204326150250180c00cfe6028090181c00c1b609409018fd03003615025024063f00f60a80c00c380b0196094090040c00cb86094090040c00cfb6094090182f2040f60a8620180c00c196024010302631819615025024fa0300360a80900c170e0196
  | 6, 1, 11 => 0x1502502406410196024010300b00c1960040c2c4030b01963100914c0c00c216094090040c00d03609409004c10300360a8090cc0c00c196408090180c00c196150250f00c098566404090040c00c196094020040c00c196024060041c00c1960a8092b00c00c19602453030031a8196024012c40305c196094094000c00c196
  | 6, 1, 12 => 0x94dd0f00c00c5660246e0040c00c1b6428090040c00c196150a30f00c00c5661cc09030030881960f4090180c00c1960240c00c223381960941e0180c0981b6424090040c00c196024664200c00c196150090cce5030036050250240100c17641c630180c00c32602401030030650660281e0181c00c1961502502406414036
  | 6, 1, 13 => 0x786e0040c00c196024010311000c196150250180343c19615025024060000f60a87f0187e00c1961cc090040c098196095070cc0c00c326150250f00c00d0e6028090181c00c1960a8f30180c00c1960a8094340c00c196028180040c00c196094090040c00c216024010310c00c19642c090180c00c156050250040c00c2c6
  | 6, 1, 14 => 0x9409004d100c4c609409004b300c19609401030032ac19615025024110e0446150250240c00d136028250f00c00c5661f0090180c21c1960a809030030e0166095120040c00c196150250f00305c566095110f00c00c1961501314c0c00c2162f80910c0c00c19617c090040c00c216028090180c0982160502a0240c00c386
  | 6, 1, 15 => 0xa8090180c00c2d6150250a40c00c2860a8090180c0e819615009018111b04460a806030030c41960240c00c22064156150250cc0c00cf56050090040c2c40360941e0180305c1b6094010900c00c19615025019160300360a8090180c220196094094540c00c196094094500c00c1960a8092100c00c196150640a40c00c286
  | 6, 2, 0 => 0x2401030030542861cc01030030b019609409004de0441960ac0a02406030036028090180305c21602401030260641561cc090040305c1962981e0180c00c19602406030261a8196094334640c00c32602406030034606a6094010a40c00c19615025024060bc4d60246614c0c00c2d60a80945c0c00c196150253c40c00cf56
  | 6, 2, 1 => 0x7806030b100c1b6478090040c00c196094090051d0300360281e0180c00c2d61e0090181c00c196150630cc0c00c3261511c0180c00c196028090180c00c106150250300346c286028090181c00c2d6380090040305c1960951a0040c00c196000090040c00c21502806030030b0216150090041c00c196024060040c00c2d6
  | 6, 2, 2 => 0xa8090180c00c426024b00180c00c1960240100c17064156150253c40c00c326028090180c00c2d60a818030030e01960240600c171a8196024010300306521633c1402401030036150250cc0c00c3260240c00c221b0196028060c00c00c19602813030030e0196025200040c00c196150250240647c4c6024e20180c00c156
  | 6, 2, 3 => 0x24410180c00c196150250244d0e04c60240103003054126150250cc0c00d2460040c00c2c06415602401030261b0196094660a40c00c28648c090040c00c196024010f80c00c1961cc1e0180c114196150250243300c2f6095220040c00c196094090040c134196028090183400c1960941e0040c00c1b60180c00c2c1a8196
  | 6, 2, 4 => 0x28090040c00c2160a8091b40c00c19615025024064a04c6150090184d1b04c61d4090180c098196024010300349c196094090040c00c1b6028093bc0c00c2860a8090180c098196025260040c00c196028090180305c3660a8090180c00d18605073024010300361502502406044106494090180c00c1660940901811204446
  | 6, 2, 5 => 0x94090041c00c196094a50040c00c326150090180c4a41960a8090180c00c3b6094090040c00cf56
  | 7, 0, 0 => 0x15025024063b003065c54094a5030030e0327150090180c00c6c06dcc4094090180c0981974b0250240c00c38065c0a094091c00c00c2874ac250180c00c2c065c2501829030032041971508a0180c00d2a065c54094090180c0bc0f7094093540103003065c54094091c00305c2870a8090180c2c403065c000941e0040c00c196028a90240603003065c54094021c006030037
  | 7, 0, 1 => 0x1502502406030034c1d2f094090040c00c197150250240c00c22065c7302406030031e41974ac09030030e06c065c5409470030030b0287094090186603003269c0a094090180305c197150250780c00c38065c5409409018031344c705025024061dc0c00dc250252e0180c098197028250240600c2f065d2d094090040c00c1970a8090180c00c38065c5409409070030e0197
  | 7, 0, 2 => 0x28251d83c03003065c5402464030030e0197150250180305c2c065c5402463030030e019726454094090180c00dc140a8250240603003709409018660300326dc54094760f00305c197150251880c00c38065c540940600c2f0b0197150250243c03003159c5409409018034c819715025024060304d055c54094090180c00cd07150090180c00c6c3d5c54094090193100c197
  | 7, 0, 3 => 0xa8090180c00c11065c540940901937044197150250245d03003065c2502406378112041970a8250240103003065c25024844d80c00c197028090180c2c40306dc5402406070031b0197150a50180c00c6c0c9c00094090040c00c1961502502406030da03dc0a09406030030b01971502502406030034d5c25025340180c00c197050250246614c0c00dd33094090180305c197
  | 7, 0, 4 => 0x1502518806030032e1d3309406030030b01974e8250240c00c38065c0a0240c00c381b01970285f0240600c17065c250241e0180c00c1b70a8250240603003059c0a2d8090180c00c19705054094090180c099c000a8090180305c1961500900c170e06c065c5407806030031b01970285404c0603003065c25024064e40c00c1974e0250240607003065c5448c092d00c00c197
  | 7, 0, 5 => 0x5f024010300306582525c090040c00c1970285f0180c00c2c065c2502401030030642870002a0180c00c2c065854030030e02c1b019724c54094091c00c00dc542940901864030037094090186609817065c54094090185200c197150250240103026065c5409409030030e01971502500806030033d5c0901801030b100c197150620180c00c6c065c54094090306f00c387
  | 7, 0, 6 => 0x4f0250240c00c38065c54024ff2a8031b019705025374090180c00dc54094130180c09819705025024060040c00dc54094093fcaa00cb871502502406030032e1c54024060306f00c6c702825024010300306dc54094090180c00cfb7050250253b0180c00dc14150a302406030037094061980c0982c065c78094090180c0981970281e0180c2c403065c54094090184d0644c7
  | 7, 0, 7 => 0x500a0941e0180c00dc54094090180305d437094094b80600c17065c5402433030031b0197509230240603003065cc4094090180305c1970a809018de03003065c5409541030035001971502502406030034fdc25024e20180c00c19715025024064f93d065c0a1cc090180c1141974e0250240603003065c54094090cc0c2d4037025200180c00c81065c54094092d00c00cf57
  | 7, 0, 8 => 0x310250180c00c2c065c545286e030030e0197150be0240600c17065c54094090180c098567028250780103003065c090180c00c7906415715123024062cc03065c54095490180c00c19715025024063444d131c144ac2502406030037150250240600c17521c54094090194700c197518250240603003065d45094090194400c19709409030260e081065c0a2ec090180c00c197
  | 7, 0, 9 => 0x505409409018030bdd230240603003204197094090180c00d50065c540940603003168197094090180c13481065c54094090180c00d03715025024063040c00dc250240653c0c00c197094090180c00d4e065c0a2f8090180c00c1970952e0180c00c2c065c540940953403530197150250f00c00c320a1c541cc090314b0e0197150250245903003065c54094580180c00c197
  | 7, 0, 10 => 0x15025008f103003065c54094090cc0c00c157094090040c00c19049c54094090040305c197150a30240603003159c54094092d00c00c197028253140603003065c5409409304330300370500a094090180c00dc25508090180c00cf5705054094090180305dc542f806030030b0197150251fc7e00c38065c54548090180c098157150090180c00c6c545c090180c0986c204197
  | 7, 0, 11 => 0x150250180c00c2c125c5409401030030b01971507f0187e00c6c065c2a1cc090180c00c197150250240603003085c54094060a40c00c0f705133094090180c00dc14150250180c00c2c715025024062cc033d5c0a094090040c00c197150250183c03003159c25374090180c00c567150091b8060300306dcc30a8090180c00c1971502554c3c03003065c14150251d83c030037
  | 7, 0, 12 => 0x150250240c35155065c25024065500c00c1970282502406030031a5c140285f02406030037150250240603003439c54094130180305c197094090180c00c813d5c25024061980c2d40f7150250241a03003065c000502a02406030036050540240c00c381b1c2a024060300305c1971cc091985303003065c250186600c170b01971502500806030030c9c78094090180305c197
  | 7, 0, 13 => 0x150250180c00c2c569c2a094180180c00c197094090181c00c81065c0a17c090040c00c197094a50180c00c810c9c7809406030030b01970288a0180c00c2c065c54024060300356419705025024061980c099d581502502557030037150250240c22038065c000a8090040c00c1960a8090180c30803065c0a094130180c00c1970941e0180c00c45065c250240603003558197
  | 7, 0, 14 => 0x94620180c00c81065d5c09409030030e0197094093fc0103003065c0a1cc090180c00c1b7095110240603003065c5402484030031b0197150250240c00c380b5c0a024060300332c197094093a00103003065c2a02406030b500c197028091b80c00c38065c0015025024060444460940900c170e081065c54094090300356c19709409030030e079065c000a8090180c00c166
  | 7, 0, 15 => 0x15025024062cc03065c5409406030032ac1970940c00c380b081065c0a17c130180c00c197150255800603003065c0a094090180c00c567028251a00603003065c5402406030881b01970a8a50240603003065c090186403003204197150251fc0600d5f065c54094090180c220b87028250180c00ccc065d5e15025024060315d7024630180c00c81065c54094090180305c567
  | 7, 1, 0 => 0x50250252e0180c00dc5402406030031b02d7151520240600c17055c54094970189605c197150250180c00c2c159c0a094950180c00c197050c4094090180c00dc090180305c6c204197150251d83c03003159c090180c00c6c1e4197150250240604561065c25024061980c00cb87150252540600c17065c5409409018d100c4c71cc090180103003065c2502406030033ec797
  | 7, 1, 1 => 0x150250240603003599c14150be024060300370180c00c2c1b081065c54094090180c00d657028730780603003065d641502502406030037028253480603003065c25024ff2a803204197150250180c00d630c9c54094020180c00c4c715025025620180c00dc0a1cc090181c00c1970282525c0603096065ccf028090180c00c197150061902903003065c25024060306f00c817
  | 7, 1, 2 => 0x94090040c00cd4065cc4094130180c00c197150090185307003065c54094091c0060304d70a8090180c00c19055c54094060a40c00c197050250240103003065c25008061980c00c197150090180c52ca8065c2502433030032041970a96a0240603003065c54094095a4035a0197150250256703003065c54094090180c02c0f7151520180c00c2c055c5402401030b100c197
  | 7, 1, 3 => 0x94090040c51003065c54094090180326c1771502502406030030d9c0a1cc090180c00c197028090180c00c1503dc5402406030035b419705025024061980305dc0a094090180c00c9a705054094090040c00dc25295070180c00c327150250240600c9a05dc2502406030035b019715009018c13940c00dc54094090180c00d6b7150250240600c9a0bdc2502406198c1030037
  | 7, 1, 4 => 0x5286e0180c00c81065c14094061980c00c2c715025018293440c00dc141e02502406030037150250180c00d72065c0941c630180c00c197150250243c030032e1c54094092a8035c4197150250180c00c9a0b1c540945e0180c00c1975c0250240103003065c25024010380c00c19709409198b403003065c0a094090180c00c9b7150255bc061f803065c54094090196e098197
  | 7, 1, 5 => 0x28090180c00cdf065c090180103003064157151201880603003065c540951a0180c00c1971e0250240103003065c25024061980c00c2170282a0240103003065c141502504c06030037000250240c00c220658250240c00c385d419715025024065d003065c54094060300326c2c7150250240c00d73065c73024060314b20419702825024060300320dc0a024060300306c157
  | 7, 1, 6 => 0x28e1094090180c00dd6a02406198b100c197150250180c00d1b065c540943c03003064567150250240c00d78065c54094a50180c00cf570000a04c060300306582502477030030e01971512302406030033d5c1409409030030e0817150250240603011111c54094090180c5dc037028250240609817065c0a380090180c00c1970947f0187e00c81065c54094090180c00d767
  | 7, 1, 7 => 0x941e0180c00c1906dc1402406030031b081705054094950180c00dc2502466030033381971505f0245303003085c540940901803044b87094090180c0997a065c54024ff480aa00c1970a8250240c00c38065c00094090040c0981960940941c3303003065c0a09406030260b0197150090180c00d79065c000a8180180c00c1960281e0180c00c19055c5409406098170b0197
  | 7, 1, 8 => 0x15025078060300306dc091b806030031e4197150250257d00c17065c2a02406030031b019715009018640300303dc0a0940929c0c00c197094090180c22081065c250240103003088197094090186634403131c5409409030260e019709409018662cc03065c54094090180c5f00f7094092100c00c81065c141502525c060309671502502406030035edc0901877030031b0197
  | 7, 1, 9 => 0x150a30240c00c38065c54094090198300c19715025024700cc0c00dc25024d51980c350197150090180c0986c065d82094090040c00c1971502502406030262e1c2502406030032042d7150254880603003065d8109409030030e0197028250240c00c3806dc0a024062c403044197150256000c00c38065c54094090180c00d7f715009018b100d7e065c0015025024061344c6
  | 7, 1, 10 => 0x28090180c00c19085c5409409030030e0447150256103c03003065c25620090180c00c1970a8090180c2a803065d2c0941e0180c00c197028250240603091065c54094090198700c197094090198603003065c25018660a40c00c197094dd0240c00c38065c2502401030030e0197614250240603026065cc015025024063440371502502584030030a1c250253b030030e0197
  | 7, 1, 11 => 0x28250240c00c22065c5f0245303003204197094093a40103003065c094ec06030031b0197028093bc0603003065c25024334640c00c197028090180c2c426065c0a0941e030030e0197150a518c06030030c9c0a024063440c00c157150730240103003065c540940603003628197150256240603003065c0a09409018ec00c1974e825024060300306dc0a02406030031b01b7
  | 7, 1, 12 => 0x282502406030b503dc781cc090180c00c197000250240100c1706582562c090180c00c197028250180305c2c065c5409409018c10302672640a094090180c00dc2502401030030441971502502406030033d5c5409409018b505c0f7028540240603003085c0a1cc090180c00c2d7374090180c00c6c065c0901801030031b01974ac250240c00c38065c5409409018b50bc0f7
  | 7, 1, 13 => 0x15190094090180c00dc5409406030b50b00f70500a094090180c099c540940900c2f0e01970281e0180c00c6c065c25024060300363c197150256380600d8d065c54094090181c00c1971502529406030030c9c0a094091740c00c19705054094090182605dd8c094090180c00c197094090180305d7a065c5402406030031b044715025024060304d0c9c2502406198de044197
  | 7, 1, 14 => 0x150253fc622a803065c54094620180c00c197028250240103026065c5409476030032241971502502429030030a1c0a09409030030e01971500901853030030b5c250180c00c2c5e81974ac090180c00c6c065c0a0240603003064f77000250040c00c2c0658540940900c170e019715025024b403026065c54648090180c00c197150250240600d91131c2546806030031e4197
  | 7, 1, 15 => 0x150252940603003491c54094090180c00d947150090180305c6c065c54094090180305cb870a9520240603003065c54094a50240600c2f715009018030bc6c065c0a02406030263181974cc250240c00c38065c54094090180c00d937150094800603088065c540940c00c380b0197150250240603026085c5402470030031b02871502529433030030c9c14150250180c0982c7
  | 7, 2, 0 => 0x150250259803003065c54094093fcaa00c1970285f0240c00c38065c54380090180365c197658250240603003065d85094090180305c19715025024ff1bcaa00dc54094093fd9500c19715025024060306f00dc000a809030030e019609409004de03003065c54094063040c00c3270282502406030032e1c09480061980c00c1971500918c3303003065c0a094090180c00cfb7
  | 7, 2, 1 => 0x150250243303003065d8509406030030b0197514250240666c03065c541cc090181c52c197095420240603026065c5402406190d1030037150250240366838065c54094090180c1344c74cc090180c00c6c065c54094090180c664197094091980c09838065c540180c00c2c1b01970a8091c00603003065c5409406030030b0b871516a024062c426065c541d83c030031b0197
  | 7, 2, 2 => 0x9409018660304d065c2a02406030030640f7028250245903003065d45094090040c00c197029010240603003065da0094090040c00c197028250080603003065c2a0246e0180c00c197150250240c00d9f065c2a1d8090180c00c197150250080600c17065c54094090180c00d9e702809018b100c17065c540240103003064157674250780603003065c54094096700c00c197
  | 7, 2, 3 => 0x94090180c00da2065c2a02406030032581971511e1b80603003065c0a024060300b00c19715025025a103003065c0002401030b100c19602806030b100c2c065c0901866030261b0197094061dc2903003065c0a094090180c00d03748c090186603003065c0a09409018c103003715025024f103003065c5409409018d10984c715025024063040305dc5409409018b3098197
  | 7, 2, 4 => 0x150250240c00da7065c0a094090040305c197051a6094090180c00dc0a094092d00c00c197150090180c00da5065c0a424090180c00c197094094b80c00c38065c251e8090040c00c19715025024b400c17065c54094090180c00d51715025018c1030030b1cc409409030030e01970500a094090180305dc54094763043c030037690250240603003065c54094090180c00da37
  | 7, 2, 5 => 0x1502502433030030c9c54094b4030030b0197150250182903026065c54094060f0b300c197150250240600c17085c000502502401030036150b60240603003055c14028250180c00c2c7094090040c00c17065c542f809030030e0197028091b8060300306dd2d094090180c1141970290a0240603003065c2502406030031e41b7050540940600c170b1c73094090040c00c197
  | 7, 2, 6 => 0x505409409030030e1c0a094090680c00c1970246e0180103003065ca302406030032041970252e0180c00c6c065c540947f0187e00c197028250040c00c2c065c250252e0180c00cb870940901866030033d5cc402406030031b0197028250240603003085c54024530300349c197150256a0090180c00dc2b1502502406030037028090180c43003065c14094090180c00d7a7
  | 7, 2, 7 => 0x281e1b80603003065c54094090180c00c107094091980305c38065c2507806030031e419715025024ff00daa065c54094090181c00c2d7150251880603088065c54094060a40c00c287094090180c00c81111c5409409030030e1a97094090040c2d403065c0a1cc090180c098197094090186607003065c25024d54ec0c350197094a501866030030c9c5409406030030b0217
  | 7, 2, 8 => 0x1e0250240c00c38065c54094090180c6b80f7150094800600c11065c14150090180c00c6c7150250240600cf8065c545a8062c4030b0197024061986403003065c0918c061980c00c197094620186603003065c0a17c090180c00c217094a50240103003065c25508090180305c197150256b40603003065c5409409018036b01970a8090185303003065c5402406030036ac197
  | 7, 2, 9 => 0x6cc250240c00c38065c54094096c80c00c197024061980305c6c065c54094093fcaa220197094091c00c00c810a1c0a09409018b300c197150090040c00c6c065c2550806030030b0197028250180c00cab065c146c42502406030037150250183003003065c546c0090180c00c1971502504c0c00c38065c1461425024060300371502502406030036bdc251980c00c380b0197
  | 7, 2, 10 => 0x500a02406030b100dc54094090180c00c2d715025018d100c2c131d4a0a8090180c00c19702406030261b175065c54094062cc030b0197094090180c00c6a065c25024ff198aa00c197000540943c0300315982502406030031e419715025024c1030030a1c54094090cc0c00c4c709409018030bc81065c25024061980c1bc0370940941c0603026065c0a09409018d100c4c7
  | 7, 2, 11 => 0x15025024060d003065c54094066d8036d4197094760f00c00c81065c5409409018de044447150094800603026065c5404c06030031b019715025024d535017065d6a094090040c00c19733c546d0090180c00dc54094700a40c00c287570250240603003065c061980c00c2c1b01971502502470030ee00dc25024662b00c00c197150250240600cfc065c141502500806030037
  | 7, 2, 12 => 0x150251fc062cc03065c250241e0040c00c197028250182903003065c54094090180c00c8c70a809018d103003065c000941e0180c00c1b60a8090183c03003065dba094090180305c197150250182900c17065c5409409018036e4197094091983303003065c5409409030030e0567028090040c2c403065cc4094090180c00c217150250240c6e1b7065c0a094093540c350197
  | 7, 2, 13 => 0x28730240600c17065c546f8090180c00c1974942a0240603003065dba09406030030b0197151bd0240603003065c2a024060300306432705054094092d00c00dc54094096f00c00c197151520240c00c38055c5409497030960e0197151bb0240603003065c09030030e06c20419717c090180c00c79065c801502529406030037150252540c00c38065c54094d5030d40b0197
  | 7, 2, 14 => 0x28730180c00c2c065c0a09409018de0441971cc09018660314b065c54094060cc0c00c3275286e0186603003065c5425406030031b0197151230240603026065c541b8061b40c00c197150250240c00dbf065c2a024060307e00c1971502502406344f000dc54094093bc0c00c287028090180c09819055c140282502401030037150090180c00c6c159c54094090180305c367
  | 7, 2, 15 => 0x947f018661f803065cea094090180c00c197028254680603003065c00028090180c00c21615025018de0442c065c250240103003320197028540240607003065c0a0240603003054287028250240c00d73065c54095c20f00c00c19715073024060314b0b5c54095c10180c00c19715025025c003003065c250250d1980c00c197150970180c2586c065c001cc090040c00c196
  | 7, 3, 0 => 0x240600c171b175065c140954202406030037150251880600c11065c54094130180c00c21771854094090180c00dc54094090300326c38715025025c503003065c5471009030030e01970502502466030030e1c54094090180c0981b74bc250780603003065c54094090180c00dc370940941c0600c17065c0a380090180305c197050545a809018b100dc540940903003268387
  | 7, 3, 1 => 0x724250240103003065c2a024060300321c197150250240600c00065cbe02406030032041970a8090180c00c19131c54025200180305c197024061dc6403003065c2541c06030030b019715025254061f803065c5409406031c80b01971502502406030263d5c0a478090180c00c197151230183c03003065d2b09409030260e01970a8090180c00c2c065c54094090180c00dc77
  | 7, 3, 2 => 0x150250780603026065c5409409018030e4197150090180c00c9b1b1c25024841980c00c1971502502406031cd00dc54094090180c00dcc709409019cb03003065c14024061980c00c6c7150250240607026065c54094a50180c0983270180c00c2c1b175065dca094090040c00c197150250240c00c82065d2c094090180c098197150090180c00c9a1b1c1415025024062cc037
  | 7, 3, 3 => 0x1502525c063040c00dc540246e0040c00c197150251880603026065c540942903003064287028250240c09838065c54094972d00c258197094090186603088065c2a1fc090180c00c197150250240603003741c5448006030030b019709409018010300306dc250240103003114197095cf0240600c17065ccf0500a02406030037150250240603003739c5409409098170e0197
  | 7, 3, 4 => 0x5054094060a40c00dc2a02406030031a8197150250187e00dd4065c25024061980c00c2d7000090180c00c6a065854094090184d05c19702825078060300306dc540940c098380b0197150250240674c03131c250240603003748197150250183c030033d5c0a0240600c1706415705054094093540c351dd11502502406030037150090186403026065c54024630180c098197
  | 7, 3, 5 => 0x94090040c2a803065c54094090180c1bc2674e8250240603026065c0a02406030261b0197028090183e03003065c540940901803760197094090180c00dd7065c2575806030030b0197150090182605c6c065c146e82502406030037028254880603003065c5448c090180305c197094091991703003065c0a094090180c134197094090180c00dd5065c9d1502502406030037
  | 7, 3, 6 => 0x151da0240c00cce065c54094090180305c1b717c2a0240603003065c0a025260180c00c1970500a1cc090180c00dc540180c0982c1b0197151230180c00c2c065c2504c0603003204197094090040c39c03065c54024061900c00c287150250180c1342c065c54094093fcaa098197150250240676403065c25078060040c00c197000090040c00c1905580a0180c00c2c064157
  | 7, 3, 7 => 0x252e4800603003065c5409406030030b01b7150090180c00c6c775c5409495018b300c197150250240600c173d5d2b0940900c170e0197094975080603096065c141502502406378117028090180c00d27065c0a1cc090040c00c197604250240603003065c0a094090180c00c1b717c091985303003065c54770090180305c19776c250240c00c38065c54094090cc0c098197
  | 7, 3, 8 => 0x150250180c00c2c3d5c25254060300320419715025024060bc1903dc54094090180c00c4474ac25030030e02c065c5409409018032684c7150252940600c170c9d2c094090180305c197151e00240603003065c54094090180c77c19709409019de03003065c25024060040c00c1971502525c062cc96065c54094090f00c2201970282502406030033d5c250240603003204567
  | 7, 3, 9 => 0x150251880600c17065c1402406030031b17571f02a0240603003065c0a0940900c170e0197028250780603003065c54094060300378c1971506e0180c00de2065d520240603003204157150090180c00de1065c2525c06030962041970285f024060300306dc54024701900c00c287150250780600c17065c0a094090181c00c1970282529406030030c9c140940941c06030037
  | 7, 3, 10 => 0x150250cc0c00c190c9c540940305c380b019717c090180103003065c5409409019e500c19705054025200180c00dc54095e402406030037548250240103003065c2a0240603003098197028251880603003065c54024061900305c197094097140c00c79065d2b094090180c00c1971500918c0600c17065c5409406070030b01971514a1b80603026065d2c09406030030b0197
  | 7, 3, 11 => 0x150250240600c2f065c5401864030030b0197028090180c00c190b5c5409409019e800c197150630180c00c2c065d2f094090194400c19709409030030e17a065c540947f0187e0981971502502470030030a1de7150250240603003702825030030e02c065c5409409030030e1357150130185303003065c250240603003798197150250240c2d43803dc54094090183e044197
  | 7, 3, 12 => 0x94090180c00c9a205c0a094093fcaa00c19715025024067a40c00dc0a1c4090180c00c197150250250d030030a1c25024c90040c00c19702825024060306f00dc54094090180305c1970285f0780603003065c901502502406030037094091c00103003065c2a024d50180c00c1970505409409030260e1c54094090186f00c1774e8250240600c17065c0a0240600c171b0197
  | 7, 3, 13 => 0x150251d83c03003065c0002401030031b0196150250180c1bc030b1dee15025024060300374e8250180c00c2c065c251d8090040c00c1970285402406030030b5c0a0180c00c2c1b019715025024b403011065c14028090180c00c157150090180c2d46c03dc75024d50180c00c19715025024067b403065c5409406030037b1eb7094090180c00dea065c540180305c2c1b0197
  | 7, 3, 14 => 0x9409018af03003065c14150090180c0986c7028090040c00c19055c0a094090cc0c00c1970505448c090180c00ddf2094090180c00c197094090040c00c1903dc25024b47c40c00c19702406030031b17a065c54094ff2a8030b0197150257c00603003065c5409406030030b0197150250243300c17065c1415025024060304d7094090180c00c9b205c54094090180c00def7
  | 7, 3, 15 => 0x1502502406030260b5c540940901803668197028091b80603026065c250240609817204197094090180c09879065d8509409030030e0197094090040c00c1906dc0a17c090180c00c197150250cc0c00c2c065df5150257d0060300371502502406344030bdc540240c00c381b0197094090040c00c96065c54094062c80c00c197150250240c00c382e1df3094090180c00c197
  | 7, 4, 0 => 0x94091986d03003065c2a25c090180c00c197150250080c00c38065c0a0240c2c4030e0197150730240652c17065c54094090040c00c1b7690250180c00c2c065c5409406030030b1a371514a1b80600c17065c254b8620180c00c1970a8090180c00c190a1c144ac250240c00c387150be0240607003065c54094090180c00df67150090180c00c6c2e1d4609409030030e0197
  | 7, 4, 1 => 0x50540941e0180c00dc0a0947f0187e00c19715025024066b811065c54095fc0180c00c327150730180c52c2c065ca3024061980c00c19705054094090181c00dc144b025024060300371502502406031fb065c54094093040c00c38715025025fa0180c00dc25025f90180c00c197150250240603003119c540943c030037e0197094090180c00df7065c250180c0982c204197
  | 7, 4, 2 => 0x5054024061900c00dd700941e0180c00c19705054024630180c00dc540941e0040c00c197150250240603003521c141502518806030037094090186603003111c5409406030037f4197150020180c00c6c065c14028250240c00c3870a8090180103003065c25024ff4b8aa00c19715025024060300350dc5417c0914c0c0981970286e0183c03003065c14150250240305c387
  | 7, 4, 3 => 0x150258000603003065c54094090180c00dff70513a094090180c00dc14028090180c00c6c7150250248400c17065c481502502406030037050540240600c171b1c5409409030030e02170a8090600603003065c5425d230180c2581971502502406030032fddfe094090180c00c197050540940c00c380b1c0a024130180c00c19715009018c1030031b1c00028090181c00c196
  | 7, 4, 4 => 0x528250240103003065c1415006030030b06c7094090186600c2f065c54094090180c099c37028250240603088065c0a02401030031b0197150250240603003811c54094c50180c00c197150250240622017065c540960303003808197094091c066030030a1c1415025024ff2a803705054094090180c00de01094090180c00c197150092d00c00c6c065c0a094092100c00c197
  | 7, 4, 5 => 0x95420240c00c38065c0a094090180c00c2d7150250180c2202c065c54094090180c00e077150250240600c170b5c141502502433030037151010240603003055c5402406030031b0217150250080603003055c0a0246e0180305c197818250240600c17065c545a8092c4030e0197094090180305c79065c54094090180c00c497150252100c00c2c065e05094090180c00c197
  | 7, 4, 6 => 0x1502504c0603003065c2502406030b52040f7150250240682003065c000246e0040c00c196150250240603003569c54094090180c00c6970286e0180c00c2c065d82094090180c00c1b70940600c170b081065c250180c00c2c1e419709409004d103003065c0a228090180c00c197094090043c03003065c54094970180c258f57094761983c03003065c2502406030265d4197
  | 7, 4, 7 => 0x94098280600c17065c000a80914c0c00c196094090040c1f803065c5417c0914c0305c197508090180c00c6c065c25024061dc0c0981970005409429030030a1814094090180c09881702466030030e06c065c0a094090180c00c8c71505f0240103003065c25024010300306432715025024d100c38131c54094092cc030e0197150250240603003825c5409406030030b02d7
  | 7, 4, 8 => 0x15025024060320d065c5402406344031b04c7094091985303026065c54094090180c00c567674250240103003065c54094680180c00c197830250180c00c2c065c54024062cc031b0197151bb0180c00c2c065c54024062b00c00c157150250180c00ccc065c2a094090180c0981971e05f0240603003065c1415073024060314b7050545286e0180c00dc54094090300382c287
  | 7, 4, 9 => 0x150253480603003065e131502502406848037150250240603003845c250240603003088197094090180c00c812e1c25008ba0180c00c19784054094090180c00ddba09409030030e0197050540947f0187e00dc5409429030030e019783c250240603026065c54008b90180c00c197094098380603003065c54094090180c00c4b71505f14c0c00c2c065c2a024ff0180c00c197
  | 7, 4, 10 => 0x94090040c00c19131c54094090180c00c4e702406030b100c79065c54094a5018290300372f42a0240603003065c5401829030031b019702825025c503003065c0a094090180c0981b7850250240103003065c0a1cc09030030e0197028090180c07003065c2502401030030b019702809030030e0ce065c54095c0030030b0197150093540c3506c065c250252e0180c220197
  | 7, 4, 11 => 0x94dd0240603026065e18094090180c00c197094090180103026065c54024060300385c1572f8090186603003065c250240600c175d419705054094092100c00dc250080603003204197150258580603003065c25508092d00c00c197094094ec0603026065c5428c090180c09819715025024de04438065c54095fc0f00c00c197094091988603003065c54094090180c854197
  | 7, 4, 12 => 0x94090187700c17065c0a0941e0180c0981970500a0246e0180c00dc14094090180305c8170502502406030031e5c250180c00c2c5d41970a8090180c00cd4065c54094970cc0c00c19715025024b42cc03065c54094090180c0984470947f0240103003065c25024701dc0c00c28700054094090182f03d825024063040c00c81705054094090180c221c140a8090180c00c197
  | 7, 4, 13 => 0x5409433030030c9854094090180c00c837150a30183c03003065cdd28c090180c00c1970240c00c381b175065c0a0246e0040c00c197150250240604419111c2502401030031e4197094092d00c00c81065c5409406304290300374ac250240603026065c2a0240603003064167150251c43c03003065c5f3100914c0c00c19715009018de0446c065c2502507030030e0197
  | 7, 4, 14 => 0x25070180c00c6c065c54094090182f098197028092780603003065c00028090180c00c2d61502502406030113d5c2502406030032042171502586c0603003065c5402520030030e01971502502470030260a1da0094090180c00c1b7094091985300c17065c540940901a1a00c4c7094061dc0c00c2c065c1409406030030b0817150250240603003865c2a094090180305c197
  | 7, 4, 15 => 0x1500948006030032e1ce115025024060300371502502620030d4065c2550809018b300c1970505417c0914c0c00dc5f094090040c00c1970946614c0c00c2c065c0a094090180c0981971516a0240607003065c540940901a1f030037094130186603003065c2a09406030030b0197150250240609817065c540940603096878197150250180c00e1d065c540940603003870197
  | 7, 5, 0 => 0x514250780603003065c54094090304d0e0197094098900603003065c542f809018b100c1973a8be0240603003065c54094090180c00c517150250180c88e22065c0a0240c00c38064157150250240600c2f0a1c0a094090180305c1b7150250180c0982c065d6a024062c403204197150258840603003065c540780603003064157150251d83c03026065c54094090180c00c507
  | 7, 5, 1 => 0x150250240c00e2a8a5c5409409019df05c1970285f0240603026065c25374090180305c197094090180100c17065c2502406304e6030037094090186603003159c000a8090180c09819615009030260e06c065c5448c09030030e019715228094090180c00dc250253b0180305c197150a30240600c17065c54094090180389e267028a20240603003065c54094098940c00c197
  | 7, 5, 2 => 0x953b0180c00c2c065c5428c06030030b0197028a50240603003055c2502406344032044c71507628c3c03003065c25254061980c00c197094090180c00e2b065c54094090180305c4471505f04c5303003065c540940929c0c00c19709409018b300c81065c2a024060300352c1970940941c0603003055c54094090180c00ddd700025024010300306d80a09406030030b01b7
  | 7, 5, 3 => 0x150250240c00c3806dc250240103003098197150250180c00e2e065c0a0941e0180305c197094dd0180c00c2c065ddb094090180c00c197094060040c00c2c065c54024060304d1b0197150250257d03003065d52024061980c00c157094970186603096065c54094a50180c368037150250262d03003065c251d8dd0f00c00c197028250240603003111c54094098b00c00c197
  | 7, 5, 4 => 0x150250240c00c383d5c25024d5030d4204197150250180c00e32065c14094090180c00d757150250180c00c2c111c54094090180c00e3174ac250240600c17065c540240614c0c00c217094090180c00e30065c250262f0180c00c197028090180c00ca8065c54094090196e00c197
  | 8, 0, 0 => 0x15025024d5030030e01980000a094090180305c19715025024ff018aa00c19802825024060300304419815025024068d00c00c19815025024060300306633815025428090180c00c1981502502406030035f8198150250240600c1105c19851454094090180c0981981502525c090180c044198094090180c1f803204198028541cc090180c00c198150250240c00c260e019815109094090180c00c198150250180c00c380b0198
  | 8, 0, 1 => 0x150091c0061900c00c1980002502406030035e819715073094090180c09819800000094090040c00c1960000a09406030030b019715025638090180305c19815025024060cc0c00c19800054094090180c2d40f715025024068d40c00c19815025024060313e00c198000540940600c170b0197150090180c00c261b0198150250180c00c110b019815025024062b00c00c19815025024063780c00c44815025024060310c00c198
  | 8, 0, 2 => 0x15025024063780305c1981502502406031b800c19815025024068e40c00c19805054094090180c00d4b8150258e0090180c00c1980005409409030030e019715025024060323700c198094090180c00c810644c81505f094090180c00c2181500935406030031b019815152094090180c00c19800014150250240603026715025024060302605c198094090180c00c2c204198150250256f0180c00c19815025024068d80c00c198
  | 8, 0, 3 => 0x150250240600e2705c198150251d8090180c00c19815025018de030030b0198150250250d0180c00c19800054094090180c00cb870940901866030031b019884c54094090180c00c19815025024060300385c1980947f02406030032041988ec54094090180c00c1981502502406030036a81981502502406030b509819815025024060321200c198150090180c00c6c8e819802825024063780c00c19815025024700180c00c198
  | 8, 0, 4 => 0x5054094090180c00c3881502502406030030663e86800a094090180c00c1981502502406030b500c28851454094090180305c1981502502406030038f419802854024060300306415800185094090180c00c1970518215025024060300381502502406030035f019805054094090180c2c40381502525c09030030e019815025294090180c0981980005402406030031b0197150250240c00c380642881523c094090180c00c198
  | 8, 0, 5 => 0x150250240603003064f580005409409018c103003717c25024060300320419815025024060300390019815025025410180c00c1985145409406030030b019815025024063440c1341981509702406030031b019800054094020180c00c1970000a02406030b100c1970940901866030aa00c198150090180c00c6c0642881502502406030030641b815025024060323f00c1981502502470018d103003802945094090180c00c198
  | 8, 0, 6 => 0x1402825024060300374ac5409409030030e019802825024060300305c1981502529406030030643281502502406030037e019800014150250240600c17715025024060302606642815025026200180c00c19802873094090180c00c19805054094090180c00c11815025024840180c00c19815025024060302606415815073094090180305c1981502580c090180c00c19815025024069040c00c1981516a094090180c098198
  | 8, 0, 7 => 0x282502406030b500c198150e0094090180305c198150250240645c0c00c19815025024062d40305c19800054094090180c00c21715025024060300305428815025024062d4030bc1984b054094090180c00c19856054094090180c00c19800014150250180c00c2c7150250180c00c170b01980000a094090040c00c1971507309406030030b019815025025f40180c00c19800054094092d00c00c1971502502406030030c80f8
  | 8, 0, 8 => 0x940935406030032041981502529406030030b0198150250240690c0c00c1980002502466030030e0197000545a809018b100c1970505409409018de03003854825024061980c00c1981511e094090180c00c19802825294090180c00c198150250180c2d4030b019815025024060306f00c1981502525c092d00c00c198094090180c00c2620419815025294090180305c1980285409409030030e01981502502406030037b0198
  | 8, 0, 9 => 0x5409409018d100c4c71516a094090180305c1980005409409018b300c19715025924090180c00c1981502502406030031300f815248094090180c00c19833c14150250240603003815025024060300391c198094091c0061980c00c19815246094090180c00c1981514a094090180c00c19815025024069140c00c1984e854094090180c00c1980285402406030031b019815025024069100c00c1981505f0240614c0c00c198
  | 8, 0, 10 => 0x150250264d0180c00c19809497508090180c00c19893054094090180c00c1980940901866030030640f815025024063440c00c19872454094090180c098198094091b8061980c00c19805145150250240603003815025024060f00c00c1980296a094090180c00c198150250240600c170641580000901866030031b019715025024ff030030e019815025024060302692c19809476024061980c00c19892854094090180c00c198
  | 8, 0, 11 => 0x50541cc250240603003800054094060a40c00c19715025024060307e00c198150093fc06030031b01985781415025024060300381502525c09018b300c19815025024ff0180c00cb8805054095b40240603003800054094093540c350197028250241e0180c00c198150250180c00c2c0641580940901866030032581981502502406030261b019815025024060300306432815025024060f80c00c1981516a09406030030b0198
  | 8, 0, 12 => 0x1502502406030030664e8150250240c00cd40e01981502502406030ee00c19815025024063440c00c3280000a1cc090180c00c1971502502406030034901981502502406030aa0981980505409409030030e019815025024060300349c19809497024060300320419815025024060300382c198094090180c00c8106428805054094090180c00c17805054094090195703003815025025260180c00c198001ba094090180c00c197
  | 8, 0, 13 => 0x150257f0090180c00c1981502502406030030644c8094090186614c0c00c19805054094a502406030038150250240694c0c00c198150250240603003065eb80505402406030031b019815025024069480c00c19815025024060325100c1981502502406030030b019815025024060325000c198150251d8090f00c00c1980005409409018de04419715025024060300380819805054094090180c2d40381502593c090180c00c198
  | 8, 0, 14 => 0x150250240603003960198150250240600c171b01981502502406030030642d8000090180c00c6c5d41977280a094090180c00c198150251fc090180c00c198150250240603003066578029c9094090180c00c19895854094090180c00c19872454094090180305c1981502502406030039541981516a02406030b100c198150250254d030030e019895054094090180c00c198150090180c00cd41b0198150250240600c1765c198
  | 8, 0, 15 => 0x1502502406030031e419815025024063440c00c4c8050545a82502406030038150250240c00c3853019852825024061980c00c1981525b094090180c00c1981502502406030b300c19896854094090180c00c1981502502406031ae00c198150251c4090180c00c19815025026590180c00c19800054025200180c00c197028250240603003114198094091c0061dc0c00c19815025024061b40c00c1987245409406030030b0198
  | 8, 1, 0 => 0xa0240603003064157150090180c00c6c9781980282502406030aa00c198150250265d0180c00c19815025024700180c098198150250240c00d4b0e019815025024062a80305c19809409018663440c00c19809409018660f00c00c19815025970090180c00c1980005409409030260e0197150250180c00c2c1b01987d454094090180c00c19805054094090180c00c158028540246e0180c00c19815152094090180c098198
  | 8, 1, 1 => 0x15025019b6030030b0198094093fc0603003204198150250240c2c4030e019815025024700180c00c28809409018660307e00c19898054094090180c00c198150250246e0180c098198150250180c2a8030b01980005402406030261b0197150251d8090180c0981980005448c090180c00c19797c54094090180c00c19815025024060300355419809409018660300306432800054094090180c1341971505f094090180c00c198
  | 8, 1, 2 => 0x6085402406030031b0198150251b8060f00c00c19800054094090180c00cf5715025024064f80305c198150251d8060f00c00c19809476374090180c00c1980012b09409030030e01971502502406030030666281502525ca50180c00c1981509748c090180c00c19815025024063780c0441981507628c090180c00c19815025026610180c00c19800054094090180c00c1b7150250180c00c2c8881986085409409030030e0198
  | 8, 1, 3 => 0x5025024060300320419815025024060300364419815025024d50180c00c198000540940900c170e0197000540941e0180c00c1970940901866030030644c8150250240c00c110e019802952094090180c00c198051c91502502406030038150090180c00c381b019815025024130180c00c19800054094090181c00c19700054094a50180c00c32715152094090180305c1980012c094090180c00c1970940901866030030b0198
  | 8, 1, 4 => 0x150250240614c0c09819802825024700180c00c1980947f024061980c00c198094090180c00cd420419800054024061900c00c1971502598c090180c00c1984b454094090180c00c19800054024630180c00c19715025024700180305c1981502525c090180c00cf5805054094090180c00c6c81515209406030030b019820054094090180c00c1981502502406030035c419800054094620180c00c1970000a09409030030e0197
  | 8, 1, 5 => 0x15025254090180c00c198150250240600c170640f800054094090180c1bc0370013a094090180c00c1970000a02406030031b01971516a1cc090180c00c198028251d8090180c00c198150251c006030030b0198150250246e0180305c19830054094090180c00c198000540240600c171b0197150251d8090180305c19815025024069900c00c198150090180c00c111b01984bc54094090180c00c198000540940c00c380b0197
  | 8, 1, 6 => 0x1514a094090180c09819800054094090cc0c00c197150250180c00c2c0640f802825024060300325819815025024060300378819815025024de030030e0198150251b806030030b019815025024060326500c198000540180c00c2c1b0197150250240600c9605c198150251d806030030b01981508a094090180c00c1981502525c090180c25819805054094090180c2a80380282502406030030640f800054094093fcaa00c197
  | 8, 1, 7 => 0x15025026670180c00c19815009018de030031b019815025024063440c09819815025024060f00c09819815266094090180c00c1981502525c090180c00c19817c25024061980c00c19815025024061f803044198150090180c00c6c32c198150250240603003064288150250240c00c38066298150250180c00c960b01980282502406030030641b8151da09409030030e019815025024062180c00c198150093fd200180c00c198
  | 8, 1, 8 => 0x15025024060326a00c198150250240614c0305c19815025024060307e098198000541cc090180c52c197000545286e0180c00c197094090180c00d4b2041989a454094090180c00c19815025024060040c00c1981502502406030260643280002502406030262041975145409409030030e01989a054094090180c00c1981502502406030030644481502550406030030b019815025024060300375019802854094090180c00c1b8
  | 8, 1, 9 => 0x4ac54094090180c00c198150250240c00c170e0198150250240603003066268150250266b0180c00c198150250240600c110644c80940901866030030981981502502406030030c8288000540947f0187e00c1971507309409030030e019815025024700300306428815025024060301c00c19867454094090180c098198028540941e0180c00c198050545482502406030038150250240c00c383381985145402406030031b0198
  | 8, 1, 10 => 0x1507302406030031b01989c054094090180c00c198094090180c00c38204198150250183c0307e00c19809409354061980c00c19805054094090180c84803805054094091c006030038150250180c00dec0b01989bc54094090180c00c198094090180c2c403204198150250183c0300306432815025024060326e00c1981502502406030030666d81502501853030030b019800014150250240c00c387150259b0090180c00c198
  | 8, 1, 11 => 0x15025024ff030aa00c19805054094090180c00c0f81502502406030260644c800054094092100c00c19705054094091b8060300381502502406030038781980294a094090180c00c19800014150090180c00c6c715025025530180c00c198050540947602406030038150090180c00c171b019885054094090180c098198150250240c2d4030e019884c1415025024060300381502502406030260b01981514a094090180305c198
  | 8, 1, 12 => 0x250240600c17204197150251fc090180c0981980002502406030031e4197150253fc620180c00c19802825024063440c00c198094090180c00c1120419802825024060f00c00c19805054094090180c00c9684cc54094090180c00c19815025024063440305c19815025024060f00305c19815025026720180c00c1981514a09406030030b019815025024069c40c00c19800054094090180c2201971502529409030030e0198
  | 8, 1, 13 => 0x15025026730180c00c198000250180c00c2c20419715025024061f80305c198150a502406030031b01980285417c090180c00c19802825024060300306432815025018d1030030b0198150250183c030030b01981502502406030030a04c8150250249e0180c00c198150250240600c1706432800054094090180c00c2d7150090180c00c6c37c19815025294090180c2d4038150090180c2d4031b01980000a0246e0180c00c197
  | 8, 1, 14 => 0x9dc54094090180c00c198150250180c1f8030b01980299d094090180c00c1989d854094090180c00c1981502502406030036d4198150250240c00c3806415809497024061980c00c19815275094090180c00c19867454094090180305c1981516a09409030030e019815025024ff0180c00c198094090186603003064288150250180c00c2c06432802825024060307e00c198150250240603003500198150259d0090180c00c198
  | 8, 1, 15 => 0x282502406030030b0198150251fc060307e00c19885054094090180305c19815025294090180c00c158150250240600c170b01981516a02406030031b019805054094090185303003815025024064dc0c00c19809409018de030032041981505f094090180c0981986745409406030030b0198560141502502406030038150251d8090180c00c568150a2094090180c00c1980005417c0914c0c00c19705054094097d006030038
  | 8, 2, 0 => 0x15025024069f00c00c198150251fc090180305c198150250180c00c2c0644c8150a9094090180c00c1981502502406030030667b8150250180c00c2c065eb88505409406030030b01981527a094090180c00c198150250240600c174f41989e454094090180c00c19805054094090180c00c1981502502406030039e01980282502406030030644c81502502406030032a0198150250240600c170644c802a14094090180c00c198
  | 8, 2, 1 => 0x15025024d50180c0981981cc25024060300320419815025024065340c00c1980505409409018d10300380282502406030031e419805054094090183c0300389281415025024060300385c054094090180c00c198150251fc06030030b01989f854094090180c00c1981502502406030039f419815025024060314400c19815025024060322300c198150250243c03003064288028251fc090180c00c198050545282502406030038
  | 8, 2, 2 => 0x5054094090180c1f8038a0854094090180c00c1980002a094090180c00c197150250240c00c381b01981505f094090180305c198150b6094090180c00c198150090180c00c6c064f781502502406030f000c19805054094090180c00c3281e054094090180c00c19815025026810180c00c1987245409409030030e019800014094090180c00c81715025a00090180c00c198094090180c00c172041981502502406030039fc198
  | 8, 2, 3 => 0x54094090180c09819715025a14090180c00c19815025026840180c00c1980519d1502502406030038094093553b0180c00c19815025024ff0180c2201987245402406030031b0198094090180c2d4032041981502502406a0c0c00c198150250240603003530198000250246614c0c00c1971502502406030030645681502502406030039781980285f094090180c00c19815025008090180c00c198150250240674c0c00c198
  | 8, 2, 4 => 0x150250240c00e2a0e0198150730240614c0c00c19805214150250240603003815025024060302606428805054094090180c00c2c815025024060328800c19815025024060328700c1980000a094090180c00c1b7150250240603003634198150250240c2a8030e019815025025690180c00c19815286094090180c00c198151520240603003064158094093fc061980c00c198094a502406030032041981505f09406030030b0198
  | 8, 2, 5 => 0x15025024060300358c198094090180c00c8106415815025026890180c00c1981502502406030032681985a825024060300320419800054094090180c00c447150090180c2a8031b01981516a0246e0180c00c19802825024060300309819800025024060040c00c19705054094090180c00c4c805054094090180c00d5d8150bb094090180c00c198150250240600c2605c1981502525c090180c0981980005428c090180c00c197
  | 8, 2, 6 => 0x1502525c060f00c00c1984b40a094090180c00c19817cc4094090180c00c1980940901866030033501980012b094090180c00c1971502502406030035a019815025025840180c00c19815025024060300326c19802825024d50180c00c1980000a0941e0180c00c19705025024061980c00c1981502502406030030e0198050540947f0240603003815025024d50180305c198150be094090180c00c198150250180c00c260b0198
  | 8, 2, 7 => 0x1502502470030030e01980505417c250240603003800054094760f00c00c197150250240c6e0030e01980000a094090180c00c19700054094090180305c197150250268a0180c00c198094a5025070180c00c1981515209409030030e01980005409409018030bc1974bc0a094090180c00c1987d414150250240603003800054094091c00c00c28715025024ff0f00c00c1981502535406030030b0198150250240603003584198
  | 8, 2, 8 => 0x150250246e030030e019815025024060a40c00c198000000a8090180c00c196000540240c00c381b0197028250240603003064288150251d809030030e01981502525c090180305c198150250240600c1706428802854094090180c0981981508a09406030030b019815025024060328c00c1981515202406030031b019815025638090180c00c1981528b094090180c00c19800133094090180c00c1970005409406030030b0197
  | 8, 2, 9 => 0x150250240c00c960e01981502525c06030030b01981502502406a380c00c19815025024063780c00c1981528d094090180c00c19800025024061980c098197150250180c00c2c06428815025294091c006030038150091c006030031b0198150250243c03003350198150250180c00c2c4a8198150250240c00c380640f815025024ff018030441980000a17c090180c00c1970282525c090180c00c19815025024060300332c198
  | 8, 2, 10 => 0x15025024ff0180c09819815073094090181c00c19815025024060300389c19833c54094090180c00c19805054094090180c00c268094090180c00c6c204198150090180c00c6c0640f815025024060300306629802825024060040c00c19815025026900180c00c1981507602406030031b0198151da094090180c00c1981502502406030030668f809409018660300352c19815025024062d00c00c1981505f094130180c00c198
  | 8, 2, 11 => 0x57854094090180c00c19815025a50090180c00c198150250240603003066938000542f8090180c00c1970940901866030030e0198094090180c2a80320419815025024060329200c1980940901866030b100c19824c54094090180c00c198050540940935406030038150250240600c1706626868054094090180c00c198150251fc970180c00c198150090180c00c961b01981502580c09030030e019815291094090180c00c198
  | 8, 2, 12 => 0x15025026950180c00c19800025024061980305c197150a5024630180c00c19800054094090040c00c1970285409406030030b019809409018660300304419805054094090180c09819800014150250240603003715025024060300305c198150250240655c0c00c1981502502406030030bc19815073094090180c00c19802854094090180305c1981502502406030030540f81502502453030030e01981502502406030b50640f8
  | 8, 2, 13 => 0x15025024ff0180305c19815025024060300322419815025294090180c00c19800054094130180c00c197150250240603003064b880505409497024060300380002501866030030b019700078094090180c00c197150e0094090180c00c19815025024d50180c3501981502502406030da00c1981514a09409030030e01981502502406030269f419805054094090180c00c28815025024060300337c1981502502406030b500c198
  | 8, 2, 14 => 0x9409018663780c00c198150250240c00c386dc198150250240c00c38064328150253fc06030030b0198000250240c00c3820419715025294090cc0c00c1981514a02406030031b0198150250180c00c2c50019815025024060300306697851614094090180c00c19815025024d1030030e0198548250240603003204198a5854094090180c00c198150250243c030030e01981502502406030269fc19802825024ff0180c00c198
  | 8, 2, 15 => 0x6745409409030030e0198000090180c00c6c20419709476024060300320419800054094950180c00c19715025024ff3540c00c1981516a094090180c00c19815025024063040c00c19815009018d1030031b0198150090183c030031b0198150250240c1f8030e0198094091c0060300320419800054094090180c00c567150250180c00c2c6d419815025a60090180c00c19861454094090180c00c19815025024063440c2d4038
  | 8, 3, 0 => 0x150090180c1f8031b0198150250240600cd405c198150250241e0180c00c198150250240603003a641980500a094090180c00c198094090180c00c810640f815025294090180c00c32805054094090180305c198150090180c00c6c064328150251c0060a40c00c19815025024062c40304419815025024060300306642800054548090180c00c15700054094970180c258197094091b806030032041980285402406030b100c198
  | 8, 3, 1 => 0x15025024063440c00c15802825024060314400c19815025024060319b00c1988505409409030030e0198150250180c00cd40b0198150250240c00c380b019815025024063043c0300381502502406030030642180500a15025024060300386745402406030031b0198150250240c00c388081981502502406030030669a80505409406030030b019815025024620180c00c198028250240603003350198094090180c00c96204198
  | 8, 3, 2 => 0x9f85409406030030b019815025708090180c00c19809409018660300305c19815025a70090180c00c19815073094090180c00c2d8150250180c88c030b019800054094090180c00c9a7094093fd2e0180c00c1981cc25024061980c00c198a6c54094090180c00c1985c00a094090180c00c19860854094090180c09819802854094090040c00c19815025024ef0180c00c198150250240c00c380644c81502502406030b1098198
  | 8, 3, 3 => 0x15025024068680c00c19809409018530300320419805054094093fc060300380940901866030b500c19815025a74090180c00c198150250240603003064f7815025294090180c00c4c8150090180c00c6c0644c8a0854094090180305c1988505402406030031b0198150251fc09030030e019815025024060300357c198150090180c00c2c1b019800054094090180c00c9b71502502406030260e0198000140940901866030037
  | 8, 3, 4 => 0x152a1094090180c00c198150250240600c176341980005409406030260b0197a8054094090180c00c19815025025690180305c19872854094090180c00c198150250240600d4b05c1981502502406030263181980000a094090180c098197094a5024061980c00c1981507f02406030031b019815025024060300392c198150250269f0180c00c1981502502406344030644c800054094090182605c197a7854094090180c00c198
  | 8, 3, 5 => 0x15025024063780c09819809409018660300306415815025024060306f2a803815025024060319500c1981502502406032a400c19860854094090180305c1985a825024061980c00c198150251fc090187e00c19815025024062c40305c19815025026a30180c00c198150250240603003a881985282502406030032041984ac2502406030030e0198150250180c00d4b0b01981514a0246e0180c00c1981505f09409030030e0198
  | 8, 3, 6 => 0x6085409406030030b019815025024060300b00c198150250240600c175a0198150250180c2c4030b01980282502406030030e0198a9454094090180c00c1986e854094090180c00c198150250240600c170e019809409018d1030032041981505f02406030031b01981502502406030aa00c19815101094090180c00c198094090183c0300320419805054094090180c00cd4802982094090180c00c19815025024700180c00c0f8
  | 8, 3, 7 => 0x15025024066d80c00c1981502502406030038a8198094090180c00c81064328
  | 9, 0, 0 => 0x67454094090180c00c19815025024060307e00c19815025024060300306432800025024060300320419715025024063440c00c19815025024060f00c00c1981514a094090180c00c198150250240614c0c00c1981502502406030032581981502502406030030640f8150250246e0180c00c1980005402406030031b0197150251d8090180c00c19815025024700180c00c1980005409409030030e019715152094090180c00c198
  | 9, 0, 1 => 0x54094090180c09819715025024060300335019805054094090180c00c19815025024ff0180c00c19800025024061980c00c19702854094090180c00c1981502525c090180c00c19815025024060300306428800054094090180c00c19715025024d50180c00c1981502502406030030981981505f094090180c00c198150251fc090180c00c1981502502406030030644c885054094090180c00c1981502502406030030b0198
  | 9, 0, 2 => 0x1516a094090180c00c19815025294090180c00c1981502502406030b500c19800014150250240603003715025024060300305c19815073094090180c00c19851454094090180c00c19815025024063780c00c1980005409406030030b01970000a094090180c00c19700054094090180305c1971502502406030030441981502502406030030e019860854094090180c00c1981502502406030b100c19815025024060300352c198
  | 9, 0, 3 => 0x1502502406030aa00c1981502502406030031b019872454094090180c00c198150250240603003064158
  | 10, 0, 0 => 0x54094090180c00c197
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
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
  | 0, 0 => 0xfffffffffedc63fb4fda7f69b605792beabcbfc78afe57f15fcff33ea35a1f51b700d652b29aca6d81ffffffffffffff5d7aebebaf93fc57397e2b9e3fce7b73d9cf679ffffffffffffffffda7ed3fb4ffc2bc95f55e5b61857f2bf8afe6d80b9b5255cd64f3d496a4ba92c93f
  | 0, 1 => 0xc57397e2b9e3fc02001000400005502b42a836c00aca5651594db03feb5f5ff5b71880800410100000b9bd655cde4f3f597acbeb2f93ffffb97fffbeffee7b73ddcf679fffffffffff6e31ffffffffffdb03ea3fa1f51ffc0fe53f29fca7fe1fffafafffdb8c6bf95fcd7f36c0
  | 0, 2 => 0xa3214d5190d86053429a0a683607ffebebfff6e3101000820200003ffe001ffe93088080001010000000000000000003fbffdf7f7fffffa8d687d47fc03f94aca7f29fe05792beabcb6c3001000800200001114a4a88a48e7292d496525927fbbf72fddf7cffc0400208080000
  | 0, 3 => 0xfa8fe87d47ff03f94fca7f29ff87d47f43ea36e01fca7e53f94db03fff5f5fffb718d6d2b69ada6d80b9b5255cd64f3f596a4beb2d93ffffffffffedc6202001040400005792beabcbfc78afe57f15fcff33fffffffffffff80800410100001f51ad0fa8db807f29594fe536c0
  | 0, 4 => 0xfffd7d7ffedc63fb4ada7f69b601d46340ea30e018c24613184c303ffe001ffe9308fffc001fffa481f51fd0fa8ffe06b29594d6536c05cdeb2ae6f279facbd65f597c9fa86d41543493cf501a80ea0324fffff5f5fffff3c808004101000015e4afaaf2db0c2bf95b457f36c0
  | 0, 5 => 0x5cdeb2ae6f279ea4b525d49649ffffebebfff6e3101000820200003ffee5fffefbff808004101000000ae02f057001f80d606b01ac00f00046800041001fdffefbfbfffffffebebfff6e31fffd7f3fffdb03ea3fa1f51ffc0d652b29aca7f815e4afaaf2ff1e00400200080000
  | 0, 6 => 0xfffd7d7ffedc635fcafe6bf9b607ffca6bffd6e3101000820200003ffee5fffefbffb9edcf773d9e7eb9bd655cde4f3f597acbeb2f93faf257d5797f8f15b4ada2b69fe07d47f43ea3ff810000002000000015ca5e0ae48ff01ad4d6035927ff51ad0fa8ff806b29594d653fc0
  | 0, 7 => 0xfa8d687d46dc03f94aca7f29b606efdcbf77df3fff7db9efefb7cfffeb5f5ff5b718fff2bf9ffe6d81540ad0aa0ff002b295945653fc0fffffffffffffe020010404000062b9cbf15cf1fe73db9ece7b3cfe8c95b5465361814d2b6829a4d80a1b50550d00e1d406a03a80c033
  | 0, 8 => 0xfff9157ffacc6202001040400007fd6bebfebfe790100082020000315ce5f8ae301839edcf673d8c01bbff6fddffcffc0400208080000af257d5797f8f15fcafe2bf9fe67fffffffffffff01000820200003fff5f5fffb718fed2b69fda6d81fff72ffff598c40400208080000
  | 0, 9 => 0x2828001239dfdffefbfbfffffffdcbfffdf7ff0100082020000315ce5f8ae78ff29ad4d6535927eb9bd655cde4f3c0000008000000fffffffffffffe02001040400005792beabcb6c30ada56d15b4db03ffe05fffe933f808004101000000005050000061bfbffdf7f7ffff
  | 0, 10 => 0xfffd7d7ffedc63fffada7fffb607fd7febfebfff901000820200003fffff5fffffd880800410100001ffffff00092087ffffff0002480af2000579248215fc0002bf89202e6d49573593cfd65a92facb64fffff5f5fffff3c80800410100001fff22afff7d9e40400208080000
  | 0, 11 => 0xfffd7d7ffffcf3fffafe7ffffe67d47f43ea3ff81fca7e53f94ffc2bc95f55e5fe1857f2bf8afe7f81f51fd0fa8ffe07f29594fe536c0ffaffd7fd7ff62020010404000002b94bc15c01fe035a9ac06b00febc95f55e5fe3c57f2bf8afe6d81f51ad0fa8ff807f29594fe53fc0
  | 0, 12 => 0xddf8006efa4423efb0007df69005792be80024820afe57f0000920166ba94b35c9d8ea83541d507261fff000fff49846bf8000d7f1240fff8007ffa4c23fb40007f689207d47f43ea3ff81fca7e53f94ffc3ffe001f509300fffc001fca2481fffafafffdb8c7fff5fcffff6c0
  | 0, 13 => 0xffffffffffffff0e887461d1c867d44003ea12601fca0003f944902bc95a15e5fe0857f2b28afe7f80000fff000b67b8001fff0002dbfaf27ffd797fbfd5fcfffabf9fff800141400091ce000280c00024fffffffffffffd880800410100001f51fd0fa8ffe07f29f94fe536c0
  | 0, 14 => 0xffffff800490435fcafe00012407fd7febfebfff9ffe7ff3ffcfff3fffffffffb718ffffffffffed818ae72fc573c7f9c60e3038c0f30fffb97fffbeffffff73dfffefbfffd7febfebfff9ada56d35b4ff03feb5f5ff5ff3cfff2bf9ffe7f99fffffffffffffebf95fcd7f3fcc
  | 0, 15 => 0xfedffaff6fff9ffdffefffbffffac475016239381d406a03a80e4c3ffe000b9a8100fffc001d65a001fffffffffffffffffffffffffff55aa952ad007f2a6853454d001e7fd7febfebffb1ffe7ff3ffcffc000000000048e70000000000127fffffffaf2db0c7ffffff57f36c0
  | 1, 0 => 0xc5711562b8c060e7b23c1cf630057908aabc9f478afe11e15fc7d33fffffffffb718ffffffffffed81deefffef7ff7fbffffff7fffffffffffffffffffe0200104040000286d4154340387525a92ea4b00fc000001ffedbef0000001fffb6fe0ae02f057001fbffffff7ffffff
  | 1, 1 => 0xc003806001e300e107081c207987fffffffffffff0100082020000256a4552b4793c91e08f123c1e19fffffffffffffc0400208080000ffffffffffffff0e887461d18007ffc0bfffd267ffff81affff493d57ea5eabe01ffa9ad4d7535807f8ae72fc573c7f9cf6e7b39ecf3f
  | 1, 2 => 0xfffffffffffffffffffffffffffe001c03000f1807083840e103cc3fb7febfdbffe7ff7ffbffeffffffffafafffdb8c7ff95fcfed36c050da82a868070ffdffefffbfffffffc003ffd2611fff8002020000315ce5f8ae78ff39edcf673d9e7e44009022003003fbffdf7f7ffff
  | 1, 3 => 0xfffd687ffedc23fffaca7fffb607d45c03ea1f781fca3843f947dc001400a00a00037f7ffbefeffffffdbff5fedfff3ffbffdfff7fffffffffffffffffee307185c607987fffffffffffff535a9aea6b24fc00000000048e77f7ffbefeffffffff000fff49844041fdf8082dbf
  | 1, 4 => 0xaf257d5797f8f15fcafe2bf9fe67ffdcbfffd6631fffb9effff5903ffffffffffffffed3f69fda7fe1fffffffffffffffffffffffffffffa8007fd24c23ffc0007ff89207ffffffffffffffffffffffffffc15c05e0ae003f7ed3f68fda7fe00ae02a057000c00d606801ac000
  | 1, 5 => 0xfffffffffedc635fcafe6bf9b6077bbfffbdffdfeffffffdffffffea955ab54bfe03565eb2eacbff875e4afaaf2ff1e2bf802057f124005701782b923fc06b03580d649f8602180303904886443210c8e433fff0c1fffdb2cfffe191ffff6980008d0000820000011840002080
  | 1, 6 => 0xfffd7ffffedc63fffaffffffb607ffdcbfffdf7fffff8083fff4903fffffffffffffb9edcf773d9e7f5e4afaaf2ff1e2bf95fc57f3fcc5cdeb2ae6f279facbd65f597c9ffd47f43ea3ff81aca5653594ff01736000b9a8100eb2c001d65a001fffafafffdb8c7fff5fcffff6c0
  | 1, 7 => 0xffaffd7fd7fff202001040400007ffd497ffdb7dffffa92ffff6dfffffff5fffffd8ffffff9fffffe000000000000003fbf5dc7f7f6c0fff9157ffbecf3fff23c7ffefa67fffffc0024821fda7ed00009203ffe001ffe9308fed0001fda2481fffffffffffffc0400208080000
  | 1, 8 => 0xfff8007ffa4c22e7b0005cf61001d44000ea106018c200031844103ea3fa1f51ffc0fe53f29fca7fe1fffafa00092087fff5fc0002480fffffffffffffffffffffffffffae6e1817370201d65c323acbc003fffffffffffffd6d2b69ada7f8146429aa321b0c3ffffff7ffffff
  | 1, 9 => 0xfff8007ffa4c23ffffeffffffffa86c00143402015018002a030003ea3fa1f51ffc0fe53f29fca7fe00ae02f057000c00d606b01ac0000007e80005b300000fca00016d82e6ca697354a21d6594d3acb5203bddfffdeffeff7fffffefffffff0a422a852180c08f047811e0600
  | 1, 10 => 0xc57397e2b9e3fd1a48d223498607ffc8abffd6631fff91e3fff5903bddfffdeffeff7fffffefffffff0a422a8523c1e08f047811e0f0cfffd7d7ffedc63ffffffffffb607d47f43ea3ff81fca7e53f94ffc3fffffffffffffebaf5d7d75f27fbbff6fddffcffc0400208080000
  | 1, 11 => 0x6b28005239c000d65800149feeffdbf77ff3fff7dfbefefbfcfffebff40012410fff3ff800049018ae72fc573c7f9cf6e7b39ecf3ff3fbcff9f8df6ef3779bde6e379ffffffffffffff73db9eee7b3cfebc8a0b5e492cb57f1406afe24e7fffafafffdb8c7fff5fcffff6c0
  | 1, 12 => 0xc0430060600010c886421918007fffffc0024821ada56d00009203ffe001ffe9308d6d0001ada2481ffffffffffffffffffffffffffffffd7d7ffedc63fffafe7fffb607fffffffff6e31fda7ed3fb4db0000000000000007f7ffbefefed81fff29afff5b8c7ffe534fffd6c0
  | 1, 13 => 0xfffd7d7ffffcf35fcafe6bf9fe65792beabcbfc7887443a10e8e433fff5f5fffb718fffebf9fffed80b9bd655cde4f3f597acbeb2f93ffffd7d7ffedc63fff0107ffe9207ffffffffffffffffffffffffffffffffffffffffd7f2bf9afe6d81fffffffffffffffffffffffffff
  | 1, 14 => 0x7ff8005b3dc00001000000007ffe183fff2611fffc323fffc903fffffffffffff808004101000001808600c0e41221910c8432390cfa8feafd47ff9ff94fcbff29fffff6c003fb52601fef8003fdf4902bc95f55e5fe3c56d2b68ada7f80b9bd655cde4f3e1910c8c32390c
  | 1, 15 => 0xffffffffffffffffffffffffffffd47f43ea3ff81025812e04b003ffffffffffb718d6d2b69ada6d80b9bd655cde4f3d496a4ba92c93ffffffffffffffe020010404049fa86d4154340387aee57735dcff31737acab9bc9e79450a2928a0d8146429aa321b0c2b695b456d36c0
  | 2, 0 => 0xffffff80049043fb4fda00012402e6c0017350201000000200000028c853546436186baf5d6d75f27ecca5b56652773969eb4f2d3c9fffffffffffffcf202001040400007ffebebffffe79fffd7f3fffff33fff5f5fffff3cfffc041fffa4815e4afaaf2db0c2bf95fc57f36c0
  | 2, 1 => 0xa6515ad328d89c55f2af8abe367ffd7febfebfff901000820200003fffffffffffffd7f2bf9afe7f98b9b8605cde49275970c8eb2f90cfffffffffedc63ffffda7fffb607ffdcbfffdf7fffffb9effff7dffffee01ffefbc8fffdc21fffbee1fff000fff49846bf8000d7f1240
  | 2, 2 => 0xaf2430579768b15fc8642bf9da67fffffffffffffada56d35b4ff03bddfffdefb6187fffffefffed81deefffef7ff7fbffffff7ffffffaf257d5797f8f0a235119446019fd47f43ea3ff81fca7e53f94ffc3febff5ff5b718fff3ff9ffe6d81fff000fff498475d6000ebad000
  | 2, 3 => 0x3a8c681d461c03594aca6b29b607ffeb43ffffe11fffd653fffff03fffffffffffffd6d2b69ada6d81f5102ffa8499bff2806bfe5124f05701782b800fca6b53594d601ffd47f43ea3ffcffca7e53f94fffebc95f4001241056d2b680004901fffffffffffffc040a23808093f
  | 2, 4 => 0x2828000030c0005018000019fffebebffffe79fffd7f3fffff33ffffffffffffffffebf9fffed81f51fd0fa8ffe05c20e10b840f30fff8007ffa4c23fff0007ffe9207d47f43ea3fe01fca7e53f94ff03ea2001f50930080000010000001fff000fff49847ffe000fffd240
  | 2, 5 => 0xfffffffffffffffffffffffffffffffffc0024821ffffffc0009203ffffffffffffffffffffffffffffffffffa8db887fffffffe536c0ffffffa86c974fffffffd40725982b800015c0010035800006b000315d1a18af140839ee30873dc5018ae72fc573c7f94d6a6b29ac93f
  | 2, 6 => 0xddffb7eeffe7ffefbf7dfdf7f9ff7bbffc0024820ffffffc000920357ee5fabe79ff80800410100001deefffef7db0c3ffffff7fff6c0ffffffa22db3dfffffff94976dfd190a6a8c86c3021810c04301801737acab9bc9e7eb2f597d65f27ffffffffffffffc0400208080000
  | 2, 7 => 0xa4b525949601ff3b9eff9dcfdfe7bfbdfcf7f3ffe048415024301810c08602180c01ffffff4059269fffffff280e4b3ef77ff80049041ffffff80012407fffffffff6e31ffffffe0209202bc95f40816c3457f2bf80245b19ffffff5cdf6fbfffffffeb2fdbf
  | 2, 8 => 0x5cdeb2ae6f279facb525f596c9fffffffd4364ba7ffffffe0009203fffffeb9bedf7fffffffd65fb7eb9bd655cdc0807597acbeb2f000fbafed7dd7ff6202001040400007fffffc0024821ffffffc0009202bdd5ff5effe3f57febfeaffff9e0a402a052001e00d006801a000c
  | 2, 9 => 0xaf257d5506d8415fcafe2b29b60000000143493ce0000002a0324fd737acab9bc9e7eb2f597d65f27ea1b50550d00e1d406a03a80c033c5700062b84020e7b0001cf61007ffff43fffff91ffffe53fffffc3ea3fabf51ffc3fe53f2ffca7fe7fffffffffffffca6853494d06c0
  | 2, 10 => 0x15dcaee2bb9fe60000003ffdb7de0000003fff6dfc4220002100100800000100000015e4afa8529a0c2bf95fc11e2680ffaffd7fd7fff3ffcffe7ff9ffe7ffffffffffffffff8083fff4903fffffffffffff80835d7010527e000000a322d77800000014d0b7f
  | 2, 11 => 0xa7715fd3b8d8fc57f2bf8afe367e2b9cbf15cf1feffffffdffffffc0000000000000396dcb672d9e7fffffff50d92e9fffffffa80e4b350da82a868070ea03501d406019aeff5bd77f93ff010008202000000015b400124100002b6800049015e4afaaf2ff1e3ffffff7ffffff
  | 2, 12 => 0xaf257d5797f8f15fcafe2bf9fe67fffffffffffff09204921240303cfef3fe7e37db808004101000001808600c0e4123fbffdf7f7ffff0000000000000004b025809600780000000000000fefff7dfdffffc880120440060004102080820181f51fd0fa8ffe07f29f94fe53ff0
  | 2, 13 => 0xfedffaff6fff9ffdffefffbffffbf6f7d5fb79fcfde7ef3fbcfe7fc001ffe0016cf70003ffe0005b7e000000000247380000007f7db7f55fa97aaf807fe02001040400007fff597fffb7dffffeb2ffffedfebc95f55e5fe3c57f2bf8afe7f9946429aa321b0c0a6853414d06c0
  | 2, 14 => 0xffffffffffffffaebd75f5d7c9fffffffffffffff01000820200000001ffe00124100003ffe0004900b9bd655cde4f3f597acbeb2f93f50da82a8680402a03501d40600002b80a815c007803581a006b0030000000000000000000000000001fffffffffffec7ffffffffffff0
  | 2, 15 => 0xfffffffffffffe023011c0460018000a68000482000014d00001202ac95b5565fe1856d2b68ada7f800000000000000230918446130c0fffffffffffffe02001040400000000002bc9b45800000015fc6d30001ffe0016cf70003ffe0005b7e211000108008040000008000000
  | 3, 0 => 0x5cdeb2ae6f279facbd65d49749ffffebebfff6e31afe57f20209203fffffeb9ba510fffffffd65e901ff5ffaffafffe6bf95fcd7f3fcc5cdeb2ae6f279facbd65f597c9fffffffffffffffffffffe0209203fffffea1125d0fffffff5004961f5bfd5fadffe1ff2ff97fe5fff3
  | 3, 1 => 0x2b923bc00000000d649ffdd7f6beebffb1fda7ed3fb4ffc288052144036001450a2828a0d81ffffff0059209fffffff000e483fffffffffedc63ffffffffffb6002b80bc15c007e03581ac06b003fea3fa1f51ffc0fe53f29fca7fe1ff5afafa8db887ff95fcfe536c0
  | 3, 2 => 0xa32000519048205340000a681207fffffc0024821ffffffc0009201315aca98bc8e76b2f596d65f27fffff6fffffdffc0400208080000ffffffeefff7fe02001040400007ffc003ffd2611fff8003fff490000000000000001450a2828a0d8000000000000003fbee5b7f7df7f
  | 3, 3 => 0x50da82a868070ea03501d40601980000000000000aca5651594db03fffffff51ffd0ffffffffca7fe15e4afaaf2ff1e2bf95b457f3fc05cdeb2a22d239facbd65949749faa6d49553493cf525a92ea4b24fcea31a07518700c20210184060015e4afaaf2ff1e2bf95fc57f3fcc
  | 3, 4 => 0x50da82a868070ea0050054000185792be80024820ffffffc0009200001ffe0016cf70003f680005b61ffffff045921bfffffff012e48ffffffffffffffe06b035c0d60078000003fe9b7d80000003ffc6df2bc95f55e5fe3c57f2bf8afe7f99ffffffffffffffffffffffff6c0
  | 3, 5 => 0xfffffffffffffe02001040400006effdbf77ff3ff73db9eee7b3cffea3fa1f51ffc0fe53f29fca7fe146420aa32190c0a6843014d06400007fd0005b3d0000ffe00016de79fde7fcfc6fb779bbcdef371bcffffffffffffffa88d447511806600000000000003fbffdf7f7ffff
  | 3, 6 => 0x405282a028030ca035019406019aeff5bd77f93ffd75ebafaebe4fc11404a08a0027012c096025801e00000000000003fbe0007f7d240ffffffa86c9443ffffffd4072405792beabcbfc78afe57f15b4ff03fffffe0012410ffffffefefed81fff000fff49847ffe000fffd240
  | 3, 7 => 0x54da92aa69279ea4b525d49649ffffc003ffd2611fffa80ffff49cfffe001ffe9308fffc097fffa49f5e4afaaf2ff1e2bff5ff57fffcffff812fffa4cbffff025fffe927fffffff15e6831ffffffce7b9a028c8535464361814d0a6829a0d81abf72fd5f3cffdcf6e7bb9ecf3f
  | 3, 8 => 0xddffb7eeffe7fe02001040400006001c03000f180fefff7dfdffffebc95f55e5feff57f2bf8afe7ffffff505fff49e5fffea03fffd273ffffffffffffff1a48d263498607fd7febfebfff9ffe7ff3ffcfff3ea3fa1f51ffc0fe53f29fca7fe15eeaffaf7ff1fabff5ff57fffcf
  | 3, 9 => 0xfbafed00049043fb4fda0001240000000000000008e7c73d1cfc33ffffffffffffffc2821418507201fffffffffffffc0400208080000af257d5796d8615fcafe00412407ffffffffffe79ffffffffffff33ffffff5e5fe3cffffffeafe7f988ae52f457247f94d6a6b29ac93f
  | 3, 10 => 0x7ffb6fbc0000006bf8da657babfc0024820affd7fc0009200000001deedaef0000000fffb6fe02400a012000c00400200080000ffffffffffffffaebd75f5d7c9f8000003ffdb7de0000003fb46dc000000000000007f7ffbefefffffffffffffafffe40400208080000
  | 3, 11 => 0xe773dff3b9fbfcf7f7bf9efe7ffd792be83034820afe57f10c8d203fffffffffffff8083f690105b61f75000fba49847f68000fed1240fffffffffedf6fffffffffffb79fffd417ffd2797fffa80ffff49cd737acab9bc9e7eb2f597d65f27f46429aa321b0c0a6853414d06c0
  | 3, 12 => 0x1fdffefbfbffff8000003ffdb7de0000003fff6dfd737beab9bcde7eb2f79fd65f37e00000000000003fb9fdc7f73ffc01200500900060020010004000000000bc000006e00001ac000003c001ffe0016cf70002bf80005b19fff005fff4985fffe003fffd243
  | 3, 13 => 0xfffffd7ffffff20200104040000222949511491cefefff7dfdffffd737acab9bc9e7eb2f597d65f27ffffffffffffffc0d606b81ac00f05701782b800fc02001000400000000000ea197ce000000318465fffffffffffffffd7f2bf9afe7f98b9bd655cde4f3f79fbcfef3f9ff
  | 3, 14 => 0x5dd24c200000006b689207fffffffffffff01000820200003ea3fa1f51ffc0ff7ffbffeffffe00000000000003f29f947e53ff0ffffff88449443ffffffc0012407fffffc0024821ffffffc04b923ebc95f4001241057f2bf80004901f51fd0fa8ffe07f29594fe53fc0
  | 3, 15 => 0xfffffffffffffe020511c040019fffc003ffdb659fff8003fff6d300000000000000012c096025801fff5ffaffafffe7f69fb4fed3ff0c57397e2b9e3fcf7f7bf9efe7fffffffffffffffffda7ed3fb4ffc3fffffffffb718ffffffffffed8000a00500500018006003000c003
  | 4, 0 => 0xfffffffffffffe02001040400007fffffe8ca6c31ffffffc5349b03fffffe0012410ffffffe501c967fffffffffffffc0411a48082080fadfeafd6fff0ff97fcbff2fff9a84540142003815002802a0000c3fffffe00124d3ffffffe0004967f51fd0fa8ffe07f2ff97fe5fff3
  | 4, 1 => 0xffffff9d469c43ffffffe309a6077babeb15e6830fffd7f0e7b9a00ea31a07518700c6123098c26181ffffff057920c7ffffff01ae48000000000000000a035019406019d792be80024820afe57f00009203fffffffffffff80800410100000b9bd655cde4f3f597acbeb2f93f
  | 4, 2 => 0xfef80016dffd47f43ea3ff81fca7e53f94ffc315ce5f8ae78ff39edcf673d9e7fffffffc57be7ffffffff39eefbf5cdeb2ae6f279ffdffefffbffff80000000000000d65eb2dacbe4fc00000000000003c5de2e78b8de7540ad0aa0ff003fbffdf7f7ffff
  | 4, 3 => 0x1edbf6dbdb7f9f800000000000000000000000000015c05e0ae003f01ac0d6035801e8ae52f457247f94d6a6b29ac93ffa8fe87d47ff03f94fca6b29fe06effdbf77ff3ffd75ebafaebe4fffffffffffffff80800410100001ffffff00092087ffffff0002480
  | 4, 4 => 0xfffffffffffffe53429a4a683605190a6a8c86c3001000800200002bc95f55e5fe3c57f2bf8afe7f99deefff445b67bbffffff292edbfc57397e2b9e3fce7b73d9cf679f82b80bc15c007e03581ac06b003fea3fa1f51ffc0fe53f29fca7fe1deefffef7ff7fbffffff7ffffff
  | 4, 5 => 0xfffd7d2e6e9443fffafe7597a4062b9cbf15cf1fe03581ac06b003ebc95f55e5fe3c57f2bf8afe7f995e4afaaf2ff1e2bf95fc57f3fcc0000007ffb6cb00000007ffeda67fffffffffffff511a88ea2300cd436a0aa1a01c38000001000000000000000000003fbf5dc7f7ffcc
  | 4, 6 => 0x5cdeb2ac472703acbd65f501c9846929aa34bf078a7c53e14f8fc33737ecbb9bf9e7fb6fdb7f6dfe7f5e4afa852be1e2bf95fc11e2f8cffffffe2bdf3fe020010004000002b80bc15c007e03401a00680033fffffffffffff8080041010000000000000024120000000000090c
  | 4, 7 => 0x5cdeb286072093acbd65a191c867f6ffd7fb7ffcf00000020000000000000a1a01c300000015018067fffff5ffffff7fffffdffffffffffffffeefff7fffffffffdf7fdf8001cbc000d1ee00039ec00034ff77facbbbfd9effbef597f7df67ffffffffffffffffffffffffffff
  | 4, 8 => 0x519048200000000a681207ffffffffffffffffb9effff7dffffffffffffffffbefdf7f7dfe7f9aef6fcd7fc7fbdf7efb7beff3ffffeb2ffff6fbfaebd65f5d7c9f9d46340ea30e0100000020000002bc95f4181ec3457f2bf88647b180000003a841800000000c611040
  | 4, 9 => 0xfffffffffffffffffffffffffffffff597fffb7df01000020200003ea3fa1f51ffc0fe53f290004901ffffff5cdf6fbfffffff8002480188c200c46040308084061018007fffffc0024821ffffffdfdffffffb7acbfdbdbe7ff7f597feff6fffffffffffffffffffffffffffff
  | 4, 10 => 0xaa05685507f80000000000000007fffffffb7ffefffffffffdffffc00000000000000000000fefb6ffffffffffafffe7fffffffff3ffcaf257d5797f8f15fcafe00412405702bc2b83fc48aee57715dcff31737acab9bc9e7eb2c001d65a000b91d605c8e4f27591ac8eb2393c
  | 4, 11 => 0xffffffffffffffffffffff69ff80002be8002d86800057f0000b633ffffffffffffffffffffffffffffd1ff0fe8fff27fb9fdcff73ffcfffeb2ffff6fbffff0007ffe9207ffffff002f9a1ffffffce10bec3fffffffffffffffffffffffffff5e4afaaf2ff1e08f047811e0f0c
  | 4, 12 => 0xfffeb2ffff6fbffffd65ffffdbfffffffffffffffffffffffffffffea3fa1f51ffc0ea03501d407261b11f40d88fce07d21e90fa43f30ffffe87fffff23fb4fca7f69ff87ffffffea3ffa101000820000003ffffffffffffffed0041fda2481ffffffffffffffffffffd7f3fcc
  | 4, 13 => 0xfffffff7bffbffffffffbffffffae6f5017379381d65ea03acbe4c3ffffa1fffffc880800010100001ffffffffffffffffffffffffffffa8fe86005f303f94fca1c217d87fffffffffffffd758083aeb4003ffffff8af7cffffffffe0104901fffffffa8ffe87ffffff8002480
  | 4, 14 => 0xffffffac47b743fffffff501ed87fffffffffffffffffffee7bbefffffffffffffffffff5d7ffff6fffdbff5fedfff3ff29f94fe53ff0ef757d77bff8f1fffafe3ffffe67ffffffffffffffffffffffffffffffffffffffffd7f0041afe2481fffffffffffffffffffffffffff
  | 4, 15 => 0x2a0468150618011848c223098607fffffc15e487fffffffc06b923cea31a07518700c6123098c26181fdbff5fedfff3f597acbeb2f93fef77fff7bffbfc02001000400007ffff43fffff91fff8003fff4903ffffff541fe10ffffffeaca7f800000000570017800000001ac00f
  | 5, 0 => 0xffffffffffffffaa0d507541c987ffffebffffff9ffffff3ffffff3fb7fa1fdbffc0ff7ff29fefffe1d40fd0ea0ff603f29f947e53ff0af257d5507f8415fcafe2b29fe07fffffe8ca6c31ffffffc5349b03ea3fa0b11edc0fe53f29d407b61fffffffffffffffffffffffffff
  | 5, 1 => 0x588ea02c47270200000040000006effdbf77ff3fff7dfbefefbfcfffffa81fffdbc8ffff501ffff6e0100840080e40021010804203900fffffffffffffffffafe7ffffe67d47f43ea3ff81fca0003f944903ea3fa1541fe00fe53f28aca7f81deefffef7ff7f9cf6e7b39ecf3f
  | 5, 2 => 0xc04300607209000000000000007fffffffffffffffffffffffffffbc9ff5de5fefc7ff3ff8ffe7ff9ffffffffffffffff9ffcfff3ffcffffffd797f8f202001000400002e6f59573793cfd65eb2e0008003fffedfffffbffffffdf7ffffeffdeefffef7ff7fabf95fc57f3fcc
  | 5, 3 => 0xef7397f7bbebfdfff73dbffefbfffffffc303d869ffffffd0c8f633febfa1ff5ffc8fff3f29ffe7fe1fffffffffffffffffffffffffffffffffc295f0f3ffffff88f17c67fffffd737dbef01000820000003fffffffffffff91e08f123c1e19ffffd0fffffe47ffff94ffffff0
  | 5, 4 => 0x3ffffffffffffffffffffd75fb7eb9bd655cde4f3f501a80ea03930fa8ea07d476f03f94d407f29db87fffffffffffff73d8082e7b0803ffffffffffffffffff69fffffe1ffffffaf2ff1e7ffffff0082480
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc1f8180003f00f807e0000007801e03c3fc7807e03f00fcff33c00001e000000000000000000001f9c7c0fce0d171858c2e30b82ac03181e018e17463931c8c7238af81fe0fc0fffbbf807c03f00ffc03c00f01e0000003f01f807e00001980000cc000000000000000000
  | 0, 1 => 0xc03181e018e17400000000000000000000000000000000000000003fc00f1fe0000000000000000000199c640cce0d171858c2e30b82afff181fff8e17463931c8c7238afffffffffc0001ffffffffff0003c03f01e01ffc0fc03e01f807fe1ffe078fff000001f80fc03f0000
  | 0, 2 => 0xf331cdf998f97473d39e8e7a3eafff81e3ffc000000000000000003ffc001ffe00000000000000000000000000000007ffffffffffffff000007807f803f000007e01fe007801e03c000000000000000000000000000000000000000000000199e303ccf1c2e80000000000000
  | 0, 3 => 0xf001807800e103f003007e003887807e03c000001f807c03f000003ffc0f1ffe0000000000000000001980000cc00007184000e308000fffffffff80000000000000000007801e03c3804007e03f00fce023fffffffffffff00000000000001e00000f0000007e00000fc00000
  | 0, 4 => 0xf0300078180003f000007e000001fe73f0ff38f45ce3671b9c6e3abffc001ffe0000fffc001fff8001e01f80f00ffe0000000000000000cc030066000038c20607184000787fe1fc3ffffff81fc0ff03ffffffc0f1ffffe3c000000000000001e00780f0000001f800003f0000
  | 0, 5 => 0xcce3206670688000000000000007e01e03f0000000000000000003ffc607ffe385d000000000000001fe07f0ff001f81fe0ff03fc00f000e7e00071e8bffffffffffffffff81e3ffc0001fff83f3fff0003c03f01e01ffc000000000007f801e00780f0ff1e00000000000000
  | 0, 6 => 0xfc03c07e000000fc07e01f80007ff8e6fffc7cba00000000000003c0c607e06385d18e4c7231c8e2a1980600cce01071840c0e30b8080f003c0787f8f00000000001fe07807e03c03ff80000000000000003ffffe1ffffff03ffffe07fffffe00000f00ff0000000000003fc0
  | 0, 7 => 0x380000070000006678c0f33c70bbf7d98e7efb1c57fc00f1fe00000fff01f9ffe0000000000000ff0000000000003fc0fff1bdfff8e1740000000000000601800300c000031c80e06390003ccffffe67ffff1cf7ffe39effffe1ff87f0f00e1fe07f03fc0c033
  | 0, 8 => 0xfff0007ff8000000000000000007f801e3fc3fc780000000000000300c607806000018e4c7231c800199ff67ccffcff800000000000000f003c078000000fc07e01f80007fff1f3fff834400000000000003ffc0f1ffe0000fc00001f800001ffe303fff000000000000000000
  | 0, 9 => 0xfc38007ffffffffffffffffff818c0fc0c70ba0000000000000300c607806385d00000000000000199c640cce0d100000000000000fff1bdfffff9f4000000000000007801e03c0000000000000000003ffc0ffffe003f00000000000000001f8700000e1ffffffffffffff
  | 0, 10 => 0xfff03c7ff80003fff0007ffe0007f87fe3fc3fff800000000000003fffff1fffffc000000000000001ffffff00000007ffffff00000000f0000078000000fc00001f800000000000000001c00000380000003f00f01f9fe3c00000000000001ffe000fff1c0e00000000000000
  | 0, 11 => 0xfff03c7ffff8f3fff07e7ffffe67800c03c03fc81f801803f00ff403c00f01e1fe0003f01f807e7f81e01f80f00ffe07e00000fc00000ff0ffc7f87ff00000000000000007ffffc3fc03fe07ffffc0ff00fc3c00f01e1fe3c03f01f807e0000000000000ff007000000e003fc0
  | 0, 12 => 0xccf00066780003efb0007df600007801e0000000007e03f000000000cf836067c19de0f707bc1ef04bffe000fff000001f800003f0000fff0007ff80003f000007e000000007000003ff01c006003800ff83ffc001e000000fffc001f800001ffe3fbfff00007ffe7fdfffc000
  | 0, 13 => 0xfffffffffffffc0c00600181c047800003c000001f800003f0000003c00001e1fe0003f000007e7f80001fff000ffff8001fff0003fff0f0fff8787fffc0fcfff81f9fff8007e1c003fffe0007c0c000fffffffffffffffc000000000000001e01f80f00ffe07e01f00fc00000
  | 0, 14 => 0xffffff800000000fc07e00000007f87fe3fc3fff9ffe7ff3ffcfff3ffc6f7ffe0000fffcdfbfff8001806303c031c2e8c006001800710fff181fff8e177fff31cfffe38aff87fe3fc3fff80000000000ff03fc00f1fe1fe3cfff01f9ffe7f99fffffffffffff81f80fc03f3fcc
  | 0, 15 => 0xfccff27e67ff8bfc2fe17f85ffd00070000038301c006003800e083ffc0001980000fffc001c610001ffe37bfff1c2efffe6fdfffc715ff0ffc7f8007f3ffcffe7ff801e7f87fe3fc3ff81ffe7ff3ffcffc0000000001ffff00000000007fffffffff0f000007ffffff03f0000
  | 1, 0 => 0xc030006018000063901c0c7200007800003c0703807e00e00fc1c13ffc0f1ffe0000fffc1f9fff80001e00780f0ff1e01f80fc03f3fccffffffffff06880000000000000787fe1fc3c0387ffffffffff00fc000001fffffff0000001ffffffe1fe07f0ff001fffffffffffffff
  | 1, 1 => 0xcfc1be67e0e1886c63630d8c38d07e71f03f3834400000000000000c33908618399ee4eb275c9d0e4dfffffffff1c2e80000000000000fffffffffffffc0c006001800007ff81ffffc007ffff83fffff003fffffffffe01ffffffffffff807e0000000001c0e007003800e0704
  | 1, 2 => 0xf03fc1f81fff77f39f9cfe73ffae000c03000708030018006001c43c03f01e01ffc0fc03e01f807fe1ffe078fff00007ff80fcfc00000f0ffc3f878070fffffffffffffffff8003ffc0001fff8000000000300c607806000018e4c7231c800066009833003007fffffffffffff
  | 1, 3 => 0xfff0007ff80003fff0007ffe0007800c03c007081f801803f001c4003c00e01e0003fffffffffffffe199c640cce0d171858c2e30b82afffffffffffffc6003000c003887ffffffffffffe00000000000000000000001ffffffffffffffffffffe000fff00000001fff0003fff
  | 1, 4 => 0xf003c0780e0700fc07e01f83827ff8c0fffc0001fff98e7fff0003ffffffffffffffc03e01f807fe1e07f83f03ffeefe01f00fc03ff0ff00007f800003ffc0007ff80007ff8defffffcfbfff9bf7fffff743fc0fe1fe003ffc03e01f807fe01fe0780ff000001fe0fc03fc000
  | 1, 5 => 0xfffffffff800000fc07e01f80006018c0f00c70ba31c98e46391c5403c00e01ffe03000c006001ff861e00780f0ff1e01f800003f00000ff03f87fffffc0ff07f81fffff8600180303804006003000c0e023ffc0c1fffc020fffc181ffff010001cfc000e3d100019c600038ea
  | 1, 6 => 0xfff03ffff80003fff07ffffe0007ff8c0fffc70bbfff8003fff0003fffffffffffff18e4c7231c8e2a000000000ff0e007003800e3fc4000e0000070603800c007001c100007000003ff000000000000ff003300001980000e308001c6100001f80780fc000071fc0fce3f8000
  | 1, 7 => 0xf0e3c0787fef000000000000007ff8003ffc0001fff8003fff0003fffff1fffffc0ffffff9fffffe000000000000007ffe0fcfffc000fff0007ff8e073fff01c7ffe382781fe0c0000001f807c000000003c0c001e060000fc00001f8000001f9c7c0fcffdf00000000000000
  | 1, 8 => 0xfff0007ff800006390000c720001fe0000ff00001ce300039c60003c03f01e003840fc03e01f800e21ffe07800000007ffe0fc0000000fffe3e7fff068bfffc7f7fffc1506601803300001c6103038c20003fffffffffffff00000000007f81e6639bf331f2effffffffffffff
  | 1, 9 => 0xfff0007ff80003ffffffffffffff878003c3c0001f818003f030003c03801e01c180fc03001f8070401fe07f0ff000001fe0ff03fc000000fc00007ff00000f800001ff80660e6c3307cbbc611cf78c21f573cc6f79e6385d1bf4dfa37e8e2a0000000000000007003800e0000
  | 1, 10 => 0xc03181e018e1779c6ce3738dc757ff8003ffc0001fff80e3fff00033cc6f79e7fe7d1bf4dfa37effba0000000001c0e007003800e0704fff03c7ff80003fffffffffe0007807e03c038301f807c03f00e083fffffffffffffe30b185c617055807f03c03fcee80000000000000
  | 1, 11 => 0xe3200070688000c610001c15667fd9f33ff3fff7dfbefefbfcfffc3ff00000000fff3ff800000000000000000000007003800e000003ce0e01e0fe7b83ec1f707c3f3781fe0fc0fffba31c98e46391c543c3f0e1e001c303f3e0607e0067ffe000fff00007ffe038fffc000
  | 1, 12 => 0xc0030060000000c006001800007fffffc000000000000000000003ffc001ffe000000000000000001ffe078fff00007ffe0fcfffc000ff303c78180003ffd07e7e720007ffffffffc0001f807c03f0000000000000000000ffffffffff8001ffe39bfff1f2efffe73dfffc7d5
  | 1, 13 => 0xfff03c7ffff8f00fc07e01f9fe607801e03c3fc7806003000c0e023c0c001e060000fce4071f9c8000199c640cc000071858c2e308000fff03c7ff80003fff0007ffe0007ffffffffc0001ffffffffff0003fffffffffffff03f01f807e00001f9c7c0fce0d171fd8fee3fb82a
  | 1, 14 => 0xfff8007fffc00000000000007ff8183ffc0001fff8303fff0003c0ff07e07ffdd00000000000001f863e3fc3e0308f827c11f07819f00fc3f807fffff00f81fe01ffffe60003f300001fe10003fc20000000000001fe1c00000000007f80199c640cce0d101800c00303808
  | 1, 15 => 0xfce3e07e7fefb8fec7f71fdff77807e03c03ff8007f83fc0ff003fffffffffe000000000000000000001c00000e0c000000000000000fffffffffffffc0000000001ffff87fe1fc3c038607e03f00fcff303338c8199c1a21cf4e7a39e8fabe6639bf331f2effffffffffffff
  | 2, 0 => 0xffffff80000003f00f8000000000660000330000000000000000003ccc737e663e5de30b185c6170546600983300300020810404100c0fffffffffff8f000000000000007ff81e3ffc0001fff83f3fff0003ffc0f1ffffe3cfffc001fff80000000000000000007003800e0000
  | 2, 1 => 0xfcc1f27e60f9887c23e10f843ed7807e03c03ffb8000000000000003f38f81f9ffbe03f01f807e7f981980600cce01071840c0e30b808fffffffff80003ffff807ffe0007818c0fc0c70bbf9c98e7f391c57ffc601ffe3840fffcc01fff8e201f80000fc000001f800003f0000
  | 2, 2 => 0xf0030078700800fc06001f9c04781fe0fc0fffba0000000000ff003c00f01e0000003f01f807e00001e00780f0000001f80fc03f00000f003c0787f8f3f03f81fe0601980070000038301c006003800e083fc3ff1fe00000fff3ff9ffe0001ffe000fff00007184000e308000
  | 2, 3 => 0x3fce7e1fe71e8bffffffffffffffff8003ffffc01fff8003fffff03fffffffffffff00000000000001e0007ff00001ffe000fffc0000f0ff03f87f800fffffffffffe01ff807e03c03fffff807c03f00fffc3c00f0000000000000000000001fffffffffffff8001f030003fff
  | 2, 4 => 0xfc38000070c000f81800001987e01e03f3fc79c7f03f38feff33ffffffffffffffffc1f9fff8001e01f80f00ffe00c006001800710f0300078180003f390007e720007807e03c03fc01f807c03f00ff03c00001e000000000000000000001f80000fc000071fc000e3f8000
  | 2, 5 => 0xffffffffff068bffffffffffc1507e71f00000001c7f63f80000003ffffffffe385dffffffffff8e2bfffffff0000007fffffffc00000fffffff878070ffffffffe0601987f80003fc000007f80000ff000300f9f9807c7a218e738c31cf1d40000000001c0e00000000000000
  | 2, 6 => 0xc03f81e01fe777e39f1cfc73f9a87801e0000000007e03f00000003c3ff0fe1e39df000000000000019e637bcf300000dfa6fd1bf4000ffffff80000003ffffff80000007998e6fccc7cba31c98e46391c543038c0181c1a0e303181c607051ffff83fffffee80000000000000
  | 2, 7 => 0x3fffffffffe01ff998e6fccc7cba39e9cf473d1f5700c607806385d18e4c7231c8e2bffffffc030020fffffff1804011cf31bd800000006fd37e80000007ffffffffc0001ffffffc00000003c00f0000000003f01f80000001ffffff0cc00007ffffffe308000
  | 2, 8 => 0xcce320667068b8c200071840007ffffffc3c0387ffffffc0000003fffffe199c1a2fffffffc617054199c640cc000071858c2e308000f33fcdf99fff740000000000000781fe0c0000001f9cfce400000003fc0fe1fffe3f03fc1fe07fff9e1e00780f0001e01f80fc03f000c
  | 2, 9 => 0xf003c000000000fc07e00000000000003c3ffffe0000003f03fffff3ffcff9fc1e3ff0ff87fe1f076019c0400c00c17005802e008022c03000601800006390000c720007fffe03fffff81ffffc03fffffc3c03f0fe01ffc3fc03e07f807fe7fffffffffffff8e007001c007d0
  | 2, 10 => 0xfc07e01f9fe600000003f3ff7c00000038feffb8c339086180182e40b205c8100441e0078000000001f80fc00e00000f0e3c0787fef38fcc7e71f9ff67ffffffffffffffff8003fff0003fffffffffffff00031840007054000000f33ffff80000001cf7fff
  | 2, 11 => 0xfff1fffff8f9fc7ff3ff8ffe3efe018c0f00c70bbfffffffffffffc000000000000018e4c7231c8e2bffffff00c00c17ffffffe008022fffffffff8078ffc7fe3ff8e01d87ff1fc3ff837e00000000000000003ffe001ffff0003ffe0007ffe1e00780f0ff1e7fffffffffffff
  | 2, 12 => 0xf00000787f8700fc01c01f9fe27ffffffffffffe08204101040303cfff3fe7e3fdf000000000000001800600c0e0107fffffffffffff000000000000000ff07f81fe00780000000000001c7f63fb8feffb8cc0130660060004102080820181801f00c00ffe07c01e00f803ff0
  | 2, 13 => 0xcce320667fe8b8c2c617185ff507e71f03f38f45c63631b8c6e3a8003f06001ffdd0003e720007fea000000000ffff8000000ffffffffffffffff807fc00000000000007fff193fff8345fffe30bfffe0abfcc7f7fe7fe7d1ff4ffa3feffba0600180301f0e007803c00f07c4
  | 2, 14 => 0xfffffffffffffc0c00600181c0467ffdff3fffffe00000000000000003ffe00000000003ffe0000000199c640cce0d101800c00303808f0ffc3f8780003f03f81fe0600007f81e03fc007807f83f00ff0033c0c707e0600411c04e023808023fffffffffffe07ffffffffffff0
  | 2, 15 => 0xfffffffffffffc00300180060018000e6c0007cba0001cf40001f540c0030061fe1c00f007801e7f880000000000000738d9c6e71b8eafffffff81fff74000000000000000000003c3fc7800000000fcff300038f8001ffbe00031fc0007fdde1ff87f0f00e1fe07f03fc0c033
  | 3, 0 => 0xcce320667068b8c2c6100000007ff81e3ffc000007e03f00000003fffffe1980000fffffffc610001fe1ff8ff0fffe01f80fc03f3fcc0cce320667068b800c007001c107fffffffffffffffffffc0000003ffffffe0001c0ffffffff800061e07f83f03ffe0fe03f01fc07ff1
  | 3, 1 => 0x7fffffc00000001ffffff99fe6fccfffbbf9efcf7f3dffd7c00701e003e401c00e003800fa1ffffff00f0001fffffff000c003f03fc1f8180003f39f9cfe7200007e01f03f0007c07f03f80fe003bc03f00001ff80fc03e01c007fc1fe0078f0000007ff80fcfc00000
  | 3, 2 => 0xf330007998000073d0000e7a0007ffffffc0c0083ffffffc70100443000c0181c02003001800607011ffff67ffffcff80000000000000ffffffe67fe7fc00000000000007ff81f3ffc0045fff831bfff002800000000000001cf4e7a39e8faa00000000000007ffe639fffc715
  | 3, 3 => 0xf03fc1f8180707f01f80fe0201880000000000001ffffffffffffffffffffe01ffc0ffffffff807fe01e00780f0ff1e01f800003f3fc00cce32000000038c2c61000000000670100300305c01600b8020088ff39f87f9c7a2e30b185c6170541800600c0ff1e01f00f803e3fcc
  | 3, 4 => 0xf0ffc3f878070ff00f807e0001807801e00000001ffffffc0000000003ffe001ffff0003e000007fe1ffffff0cc00117ffffff030800afffffffffffffc0c206101840050000003fc3fff80000003ffcfff03c00f0001fe1c03f01f801c7f89fffffffffffffffffffffffc000
  | 3, 5 => 0xff3ffdff9ffff40000000000000667fd9f33ff3fe31c98e46391c57c03f01e01ffc0e003001c007fc1e66303f331c2e8e7a6391cf4715000ffc0007fff0000ffe0001ffe79ffe7fcfc7fbff9ffcfff3f1fdffffffffffffff1804c02300802200000000000007e73f39fce7ff5
  | 3, 6 => 0xc03181e01801046013008c0200887ff1fc3ff837fc7fe3ff8ffe0bc3300c819800220308184061001400000000000007ffe000fffc000fffffff8780003fffffffe0600007801e03c3fc7807e03f0000ff03fffffe0000000ffffffffff8001ffe383fff0020fffe701fffc011
  | 3, 7 => 0xf0ffc3f878070ff03f81fe06019fff8003ffc0001ffffc0ffff00cfffc001ffe0000fffc1fffff801e1e00780f0ff1e01fe0ff03fffcffff0327ff8008bfff0617ffe0057ffffff00c0001ffffffc6390003c0c707e063e5d1ce4e7239c8fabe1ff87f0f1ceffe77f3bfcec737
  | 3, 8 => 0xcce320667e6f800000000000006000c030007081fffffffffffffc3c00f01e1ffff03f01f807e7fffffe303fff0020fffe601fffc011fffffffffffffc0c40620189c647807e03c03ffb9f9c7ce3f38ffd3c03801e01ff80fc03001f807fc01f807c0fcff1f01fc0fe03fbfce
  | 3, 9 => 0xf33fcd80000003f3df9e800000000000000000001cffe7ff9ffe3bffffffffffffff00000000007001f9ffe7fcfffff800000000000000f003c078000000fc07e00000007ffffffffffc79ffffffffffff33fffffe1e1fe3cffffffe07e7f98006003003000e807203900e4005
  | 3, 10 => 0x7ffffffc00000001f9fe607f81fc000000007f83fc00000000000019e7fe7d000000037effba06601b033000e807a03d00f40050fce3e07e7fefb8c2c617185c150000003ffffffe0000003f00ffc03f00f81f80022ffffffffffffffffffffff0fffe00000000000000
  | 3, 11 => 0xf031c1f818f97473939c8e723ea87801e0300000007e03f00c00003fffffffffffff0003e000007fe1e66000f3300007e7a000fcf4000fffffffff8070ffffffffffe019ffffe1fffc0387ffffc0ffff00cc333800199c180e30b001c617041ffe3fffff1f3f8ffe7ff1ffc7df
  | 3, 12 => 0xf031c1f8180107fffffffffffff8000003c0fffba0000003f39ffd43339f8199c7a2e30b38dc6171d400000000000007ff9ffcfff3ffc0ff03f87f800fc0ff07f81fe00780001fc000007e00003fc000003c003ffe001ffff00001f80007f99ffe007fff0001fffe003fffc003
  | 3, 13 => 0xfffffc7ffffff0000000000000000000000000001fffffffffffffc3338c8001c180e30b185c007041fffffffffffff81fe0ff03fc00f0ff03f87f800fc00000000000000000000ff3fffe00000039c6fffffffffffffffff03001800607f90199c640cce0d1738d9c6e71b8ea
  | 3, 14 => 0x7ffffffc0000007fffffffffffffffffffe06303180c6002bc03f01e01ffc0fffffffffffffe00000000000007e01f00fc03ff0ffffff9860060bfffffff2040117fffffc0000001ffffffc0ff003c000000000000000e00700000001e01f80f00ffe07e00000fc03fc0
  | 3, 15 => 0xfffffffffffffc000f818000019fff8003ffffc79fff8003fffff303f00f81f8002203fc1fe07f801ffe1ff8ff0fffe7e01f00fc03ff0c03181e018e17473d39e8e7a3eafffffffffffffe3001800600ff403f38f81f80000e3fb1fdc7f000001e00700f00018006003000c003
  | 4, 0 => 0xffffff87e7fef800000000000007ffffffccc0001ffffffc73d0003fffffe0000000ffffffff818067fffffffffffff80019c600038eaf0ffc3f87fff0ff03f81fe07ff9f807e03c000381f807c03f0000c3fffffe00001c3ffffffe0000067e01f80f00ffe07e07f03fc0fff3
  | 4, 1 => 0xffffff9fe00003fffffff38c00067981e300c000037e83f063900003f38f81f9c7a2e31b18dc6371d5ffffff0ff00007ffffff03fc00000000000000003f03f81fe06019ff98fec00000003fe9ff40000003ff3ff9ff9fffe000000000000001f9c7c0fce0d1718d8c6e31b82a
  | 4, 2 => 0xfff8001ffff807e03c03ff803001800600ff43c0c707e06385d1ce4e7239c8e2bffffffc031c2efffffff18e47150cce320667068bfffffffffffff80000000000001c61630b8c2e0a80000000000000fcffe7ff9f8fee000000000ff007fffffffffffff
  | 4, 3 => 0x3efbf7dfdf7f9f87e01f03f0004406303180c6002bffc7ffffe007f1ffcffe3ff803e1fe07f0ff001f81fe0ff03fc00ff00fc07807ff03f00f800001fe0667fd9f33ff3ffc61630b8c2e0abfffffffffffff1c04e023808023ffffff0fc00117ffffff031800a
  | 4, 4 => 0xfffffffffffffc73d39e8e7a3eaf998e6fccc7cba000000000000003c00f01e1fe3c03001800607f901e0078000000001f80fc0000000cff1bfe7f8e1fc6ff37f8dfe38f801800c00c003a01c80e40390017c0ff07e07ffc1fc07e03f80ffe3806303c03ff2e8c7263918e7fd5
  | 4, 5 => 0xfc03c066000038fe07e718400067f8dff3fc70fe07f83fc0ff003c3c00f01e1fe3c00e007001c7f881f807c0fcff1f01fc0fe03fbfce0000007ffff8f00000007ffffe67ffffffffffffff81fc0ff0300cfc3ff0fe1e01c30000000000000000000000000007ffe0fcfffffcc
  | 4, 6 => 0xcce32000706038c2c617001c100600180303f07807c03e00f8fc33333ec9999f9e2fb0bd85f617e741e00780001c0e01f80fc00e0704ffffffe018e174000000000000007f81fc3fc007e07e03f00fc0033fff8f9fffffbe00000000000000000000000ff1e00000000003fcc
  | 4, 7 => 0xcce32060700838c2c610181c047e67f93f33ffc400000000000000000001e1e01c30000001f818067ffffe4ffffff17ffffc2ffffffaffffffe67fe7fffffffffdf7f9f8000c0c00070ba00018e40001c5733f8c999fc1a2fbef185f7df055ff9ffcffcffff7ffdffefffbffe
  | 4, 8 => 0x7998f9740000000e7a3eafffffffffffffffff98e7fff1c57ffffffffffffffbefdf7f7dfe7f986363cc3fc3e8df26f91be7f1dfffe327fff068b8c2c617185c151fe73f0ff38f44000000000000003c00f0181c02003f01f806070100000003fce3d10000000e71b8ea
  | 4, 9 => 0xfcfff3fe7fffffffbffdfff7fffffff193fff834400000000000003c03f01e01ffc0fc03e000000001ffffff0cce0d17ffffff00000000cce320667068b8c2c617185c157fffffc0000001fffffffffffffff338c9f99c1a2ff0b185fe17055ffff83fffffeefffff39ffffff5
  | 4, 10 => 0x7f80000000000000007fffffff33ffc5ffffffffc2ffe800000000000000000001fffffffffffffff0fffe7fffffffff3ffc0f003c0787f8f00fc07e00000000600180303fc4006003000c0ff203338c8199c1a2e308001c610000181c600c0e0d071818c0e303828
  | 4, 11 => 0xfffffffffffffffffffffe01ff800001e0003fc7800003f0000ff333ffeff9fffffffbffdfff7ffffff81fe0fc0fff07f81fc0ff03ff8fffe327fff068bfff0007ffe0007ffffff0007081ffffffc6001c43fffffffffffff1bf4dfa37effba1e00780f0ff1e007003800e0704
  | 4, 12 => 0xfce3207e7068b8fec6171fdc157fff1f3fffff7dfffe3fbfffffbbc03f01e01ffc0e003001c007041801f00c00fce07c01e00f803f30ffffc07fffff03f00f807e01ff87ffffffc03ff8000000000000003ffffffffffffffc00001f800001ffffffffffffffffffff03f3fcc
  | 4, 13 => 0xffffffe79ff9f7ffffff8dfbfee86670003338301c6160038c2e083ffff01fffffc000000000000001ffffffffffffffe73f39fce7ff5f00fc06000e103f00f800c003887fffffffffffffc6100038c20003ffffff806385dffffffe0000001fffffff00ffe07ffffff0000000
  | 4, 14 => 0xffffff80070603fffffff001c107fffffffffffffffffffc6391c57fffffffffffffffff185ffff055f99fe4fccfff17e01f00fc03ff0cf303c679ff8f06fd07e0dfbfe67fffffffffffffc7f63fb8feffbbfffffffffffff03f000007e0001fffffff03ffeeffffffffce7ff5
  | 4, 15 => 0xf003c078718800c40620189c647fffffc3fc007fffffffc0ff003cc03900601c780e403201c8071c1f99fe4fccfff171858c2e30b82acf31bde79ff9f400000000000007fffe03fffff81fff8003fff0003fffffe001fe00ffffffe0007f800000000ff001f800000003fc00f
  | 5, 0 => 0xffffffffffffff800c007001c107ffffe3ffffff9ffffff3ffffff3f33f01f99ffc0ff0be01fe17fe1800300c00ff200c006001803fd00f003c0007f8000fc07e0001fe07ffffffccc7cbbffffffc73d1f57c03f00001c180fc03e01c007041fffffffffffffff85fc2ff0bffa
  | 5, 1 => 0xe000007060000000000000000667190333f37dc7d63eb8fafcbbfff801fffc180ffff001ffff040000000000e00000000000003800fffffffffffffffff07e7ffffe67807e03c03ff81f800003f000003c03f00001fe00fc03e000007f819e637bcf3ff3e8c7263918e4715
  | 5, 2 => 0xc00300607008000000000000007fffffc3f3ff7dfffffff8feffbb3c06f19e1fe7c1bf0df837e7fb9ffffffffffffffff9ffcfff3ffcffffff8787f8f0000000000000006671903338345c6163080000003fffecfffff9ffffffdf7ffffe7f9e637bcf3ff3e81f80fc03f3fcc
  | 5, 3 => 0xcf3181e798e1746fd31c8dfa38affffffc3038041ffffffc0c0e023fc3f01fe1ffc0fff3e01ffe7fe1fe7ffbff3fffefffbffdfff7ffdffffff8000e073ffffff80703827fffffc333834400000000000003fffffffffffff00e007001c0e09e07f80f03ffe07e73f00fce7ff0
  | 5, 4 => 0x3ffffffffffffffffffffc617054199c640cce0d17001800e003820f00e0078070603f00c007e01c107ffffffffffffe31c80006390003fffffffffffffffffe01fffffe1ffffff0f0ff1e7ffffff0000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 678 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 678 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 678 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 678 then wireAt i else 0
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
  | 6 => 40
  | 7 => 378
  | 8 => 317
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf94c7321f1e062e3efdb81b5e7bab1f1d8df8207d443cbe2d07a94edcc52796fbeb09457bd693968ba856dffb6a86b39aef2dc3ea333bcfa9c4d230194a5db7193790eb68e3729518e0515708d021a358419a6307daa5cb77cef82a67cbf4130756cf26374ce26d76a0438155815b5654ca5cd3041147cf33906e9ef2d60ba7828f126a726495eb91fbe02a5156dc75f155f65c7152b63ae11fdfeb201b1e652
  | 7, 0 => 0x2bac62152ae907422a9d14172a5c92ff2a2fc90329eca79829e3487529aa0b9029018c1128c747de28a985ec28a63d6f2894550427b71d74276891f826bde4b626041914258bd4d223981680234f59c52341db3a231f235d231151c222ee679721af3d442174f911211c5a1e20306df0202af70e200418631fa119121bf5e1041b54284719f69888188fd68d18734bb318180f4c1817a2601720c06616db87d516d40c29165ad6cc15615c6913e77ce4137d159a120d0f3e11279cb40fa55c4c0b0790860a6cb8d80977b66d0822785407fdaa7407c4f17b075ed48a0754c31706be60580657949e060a6a3f04bc783901e8c8fe013492f700fc454700ddacaa
  | 7, 1 => 0x57b15d8555eca32755a40304554f41b654ca25a45497707f54907275547ddd8e532dee845205269551cf371f5046531d4f0792e54eb2f3744ea12be04e1cfbd54e04f6154ddd2f934cca1e894cbb6fcc4c30b8a94bd606374b74e1084ab9876f49b8a2bf483e998a47b6163b4673658a462b4d6945ec0c4144e2327043dd747242502cdc421dfd1941dca50e41ba6c90414c2a244103030f40e82652406ff8b64062af313fbb59973f710af23ea76fab3e02b9c43dab0aa53c7aba583c5a8742395d73d23957687b36f69da9369ad83b356cfdb3349c32e333a2557d32f7a62630be6335305bf111304c1ebc2ed0eb082ec2fd5d2e7bff952e615bc42bb7946e
  | 7, 2 => 0x846045eb84554d61836502b181c9447781ae02be81ab1ba081123de180b06233808616c380761e00805cd3f8803527297f7740317ebd748f7ddf8e827d6d98b07cbcdfce7c0430ef79f6d0847894c450787c9fe1783e0bd2758df98c7338033e729db504715367b170ebbd0570c409cc709007b37036c2df6f58d3dd6e295eb96e1219f96def1a866da735336d4f60246cf2899a6ba8ace66b7f01cc6b7def1f6b32bbf06a5d6d8d6a56d075695fc0e768a7d78e67938b9066a570c965cc2a0564b2fce363e0daa363d7187c62fb681962eab61a6075211c5ee1b02f5e7a70745d2738d75cd1d0635be9bf4c5bcfa0de5acaf7bb5aa7cd8a59ff99ab59f643b9
  | 7, 3 => 0xb06d5a15b02a3ea1afbf570baf581750ad3ce00bacd952d5ac7561dfaafa63baaa9ffc77a9f4ce58a9de45e6a8d2b317a890d603a80d0559a7a3524ca7a34756a610798ba58ebe02a4d55030a2ea9f99a20951b7a1bba7cca1a089eca11191f4a02b5c09a000a7f39fe539c19f777cdf9f64a5209f15fc5a9e237ed99d629d089ce06c6b9cbc98229c8253ef9c1dcc969a74c3bf9a552cae9a1ae87b99bc5e8a999c9ae199859a42996f52c497acbdb197332a1496c9b31d9602e4ce95e4a55b95b13fd7913362cd9110fd6590faa9729058e3418d44168d8d166ae68c5bedf68abfe65b89c5d390890870db88fd9e5888abae2b85325e86848f9194847892e4
  | 7, 4 => 0xd969bdaed92f797bd7bdbfb5d72631afd70669b1d60f97a1d3cc1155d39d0fdcd39c51fed28ba99ad2577271cfece1f4cfa4cb5dceb9b6ddce860bb7ce143b7dcdcd4dadcada4c69ca6a390fc952a32ec926dd4dc861f688c8122f58c714b3f2c647bb61c577fa23c55a2346c5321e52c4cb2b35c41e49cac37688c2c2931cfdc27e8ab3c213b17fc1b01240c1a1b0a8c16dae8fc1609695c0d4ca20bf9f4a40bf96f89dbf2e94b3be749380bd816734bd65de7abc5c634cbc57628bbc2d3522bbbcb110bb65c3acba856dffba7197a8b934e840b7df36a2b7ae08a2b7901c0db7599c14b73af671b720faebb69d1d95b678c9cab6595b28b4be817fb2de4f3d
  | 7, 5 => 0xfd9c6aa0fcef2995fcd4e632fcd3aad1fcd3209dfc792c06fc5978d2fb7da353faa106b5f9fe96e8f9882daaf8c4a614f880ee32f8718d19f50fedf3f48dc47df477ebd1f3730772f2eaf353f201e0c3f1993970f1927c23f14b4844f0efa983f0e783b6ee8ec002ee587d50edba0a0fed71f378ebf917e3ebcdba36ea43a18aea37daa7e991ac6fe85b1d81e7f9e7d9e7b870c0e619fd63e575d4bfe48d0c5be485ba91e3d9d697e399324ee2a5312be0943642e04c7110e02ea024df7e4a35df752a01df2f56a6deea97d0debad3e1de98d7abde2370f6db330695dae8fa02d9e617b7d9a30559
  | 8, 0 => 0x34f2412832b0539f31e4c1ee31cd2cc230f8a76830be63352fa74d922e1d54c32dbc729b2d35ae4d2c54b4db2b6edaf12a709c152a2fc90329d9da5e29c14690299e18fb298a64c928c93b4a281f543526baa37b2603f20d24ebbc022406283b227957f720e76f151fa119121f1de2f31d80e1ab1aea0a4d19d9378519cec221191da05118391aa4168f19c1166637bb165c071915d5932113d5d67113753dcd12afea6012859ef01133706110fb98ac0ebc67fb0e0815b50dd52f760b0609310ab35a530a944c7d0a7c280e09b19a3509362f25090539cd089b080606f173f90542e9eb053879fc039fa6b502364b0c01dbcf0800e490f200e34df10028e6e6
  | 8, 1 => 0x64fe0ced63e0daa3636345cc62e4a824619d587e61437d3a60e283725cd9d4965ccd19515c4adc025a2a1e475a1e39ba58d9d417586cdc5d5843cc145709eed656cab362562090c755eec6f454faa4b653af9a6d53a138d5536d36bc53166aa953064a725259d3f651e8ca485146eedb50a5f51e4d654bd94d1f0d0a4b7de2204a65c9ba4999d4f8493fdda948c49ed0479eb2bf475dbbe845c7e5234518904744bce07c4273a13c426ce24241dca50e41bedf3841a5e61041579f7d41063c8740c7e7073ff68f7c3f3c68383ef803273dd5d1c13b7a38d3394fb8b4378e462f376d5ad8375cae6736c21e2336b8da2f3674907335758c3a353ad8eb3517af45
  | 8, 2 => 0x95cf9faa95b13fd793ed392e92e93b1e924c0e4492358d309222e7708e6174548d7050208cf5db518ca08ee28c564a1f8c3337a98bfe1f158b313f378a80765f86ca8c4985d2e5c48552cf17848e7339847d64f584515c628335bccb80df7e4d805cdfa1803527297f4e6f717df89e587bf5a68f7be7163e7ba151157b9742f07b9511f57b71e4607a7d51517a73dcc578bbf1df7761408c7583527674a6dd50748f851c7356fed3712eded371246430709f29e06ffb47d66ffad12e6fdeeb236ee24f846ecbe70b6e9f6f316dc9ac696d7021b16be59fe46ba28d866b6945db6ab6de616990f2506905f1de68cac957687be4eb6673a3f36633c4bb65b7cff0
  | 8, 3 => 0xc807aeddc8056c20c78ef939c74fc98cc749d4ecc6d80480c6961c3bc647bb61c577fa23c56e85b2c397ce49c2f82f95c28895cfc2838668c25b793ec24a4dcbc0b1d38bbf203be4beaa9bedbe9151c1bca76cc7bc493651bbec2fc5ba84f501b8c5c946b6c6f64cb54ee1f2b5416367b3a73663b36f1e86b2f317fab1c03c6db1835a13b0ba412eaec60e88adb40031ad2b887fab2c30bbaa913bfaaa8f5ebaaa83b7faaa179779a9167427a8d2b317a7b45779a7a3524ca7451c10a6132c8fa3bc95ada31aba40a1f93924a0580e3a9fa8003b9e2ebeaa9e024f449d7dd3be9d74f3089c2c93259af4a6149a74c3bf9953801d983b62c4971576b396d0746a
  | 8, 4 => 0xff4ee851faf53e55faea3f8cf98822def8213c27f7e6f7f4f589f083f4ea3e47f4d53b27f4062968f3f8611cf3f7ad9df3b5d1abf1b3c92ff1585dc2f14b4844f110d2ecf0cb414af09436cef08bbb4af023cf4befced22eee40ed3bec49cb77ea6b2033ea52f08fe9b0e5b2e5af2f94e4f1973be1c2d238e04b7191dfdc66f4def13f23dedce255dec9a6b6de2301cddde4342cdd4e61d9d9ce1a0cd8a178c2d89d82d7d70629ebd64c5e49d56e1b5dd4c82989d3019eb3d2e7ae7fd1bae1c4d170931fd12c9509d0a58c92cf539ec1cf2bfc21cee4c0d7cdfdc547cc72b8d1cb56f0a8cb4cccc0cb166e46cad798a1ca247a61
  | 9, 0 => 0xf98822def7e6f7f4c2f82f957b9511f5475dbbe819d937850542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x28202000000080000001001081000002820200050404000a0808010810084228404000504040084080001081000021020000420400000a080c31082028a2104050c450808000a080800141010002820200050404008408000108100000282020042040a188a101001081000021020000420400000a080c510c202
  | 6, 1 => 0x210200004204021884101000141010021020400420400008408000108100
  | 7, 0 => 0x20000000000000010000000100000000000000000000001001081020002420400000000000908100000000000042040000000000000000010810200000000000000000000001000000000000000400000004000b0810000000200000004000000040000000800000010021020000000000000000080000001
  | 7, 1 => 0x2000000000007081000000000000000400000000000708100000002002182040043040800090810000a10200000000000000000000000800061020000c20400000004000000080000000000000000000000000000000000a10200228204004504080000000001081020002420400000008000000100012102
  | 7, 2 => 0x20000000400000010000000200000002000184080000000000000000002c2040045040800000000000000200000004000000080000000800000010002420400000000000000000108100000000020000000000050810000000100000004000000000000001001141020000000000008408000908100000001
  | 7, 3 => 0x4504080000000800000000000000400450408000000000000001000000000000000000000010000000100000000004204000000000800000010000000000000004000000000108100000000040000000000000010010c102000000040000000000840800000a1020000000000000000000708100012102
  | 7, 4 => 0x4000084080000000800000000002c20400000000000000000000000000000020000000000840800000000000000004004204080000000000000010000000200000008000000100000000000000000000000800000000000000000000002000084080086081000000000000000400058408000000080000000
  | 7, 5 => 0x2000384080084080000000000000000400000000000000000006102000000000001840800000008000000200014204000284080000000800000010000000000000004000308100000000000000000043040800860810000e1020000000200000000008a081000000010000000000000008000308100002102
  | 7, 6 => 0x40042040800840810010c1020000000400058408000b0810000a10200000000004204000000000000000010000000000000000000000080108100000000040000000000000010000a102000000020000000000000000000000000000004000000080000000000161020000000400048408000708100012102
  | 7, 7 => 0x40000000000000000000000000000008008608100002102000000040005040400840810000000200000002000000000000001000000000000000400000000000000000000000000000000000000800000008000000100000004000000080000000000121020000000000050404008408100000002
  | 7, 8 => 0x2000000000000000000000000000000000038408000000080000002000000040000000000840810000610200004204004204080000000800000000021020000000008000000100000001000000020000000400010810010810000000002000000040084080000000010000000000000000000000100002102
  | 7, 9 => 0x142040002840800000000001610200000004000000040007081000000000000000000000008000000080006102002102040000000400000000000e102000242040000000800000000000a102000000020000840800050810010810000000004000000080000001000000020000000000000004000000100000002
  | 7, 10 => 0x1c2040001840800840810010810200000000000000040000000800161020000000200000008008408000000000000000000000000800070810001610200000000000000000000000800141010000c2040000000000000008000000000024204000000040000000000000010000420400018408000000000000000
  | 7, 11 => 0x10000000200000008000000100016102000242040000000800000010000000000000002000000000000000000000020000000200058408000000080000002000000020000000000070810000a1020000000400000004000000100000000
  | 8, 0 => 0x400070810000000100000004000000040000001000000010000c2040000000000000010000000200000000000000080000000800121020000000400000000000000000000002000000040000000800000000000000100000004000000040000001000000020000000000000004000000080002102
  | 8, 1 => 0x400000008000000000000001000000040000000800000000010c1020000000200000004000b0810000000000000004000000080000000800121020000000000000004000000000000001000000000005840800000008000a10200000000000000080000001000000020000000400000008000000100000000
  | 8, 2 => 0x4000000040003081000000020000c20400000008000000000000001000000020000840800000000000000200000000000000080000000000000010000000200000008000000000000001000000040000000000000010000000000000002000000040000001000021020000000200000004000000080002102
  | 8, 3 => 0x20000000800000000001610200000004000584080000000800000020001c204000000080000001000000000001c20400000004000000000002102000000000000000800000008000610200000000000000000000000000000020000000200000008000000000000000000000020000000800070810000e102
  | 8, 4 => 0x400000000000000100000000000000040000000800000008000000100000002000000000000000000121020000c204000000080000000800000020000000000000008000b081000000020001c2040000000000000000000a10200000004000184080000001000000000000000400000004000000100108102
  | 8, 5 => 0x40000000800000010000000100000004000000000000000800000020000000400000000000000100000001000000040000000000000010000000000000002000000000000000800021020000000200000004000b0810000000200000004000000080000001000000010000000400000008000000000000002
  | 8, 6 => 0x40005840800000010000a102000000020000000400000000000000200000004000000000000000000000020002420400000008000000100012102000000000000000400050810000a102000000040000000800000010000000200000004000000040007081000000020000000400000008000308100000001
  | 8, 7 => 0x20004840800050810000000200000000000000080000000800000020000000400000008000000100000002000000040000000400000000000a1020000000000000004000000080000002000000040000000800000000000000000004204000000080000000000000000000000400048408000000080000001
  | 8, 8 => 0x4000000040000001000000010000000400000000000000100000000000000040000000400000008000000200000004000000080000001000000020000000400000000008a08100000000000000000000000000000008000e10200000004000000080000001000000000000c20400000004000000080000000
  | 8, 9 => 0x100000002000000040004840800000000000000100000002000000000001081000000010000000400000008000000100000001000000000000000000000008000000100014204000000000000001000000010000000200000000000000100016102
  | 9, 0 => 0x80000001000000020000000400000008000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 127 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 127 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 597 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 597 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1356 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1344 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1356 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656)))))) (range_split (range_split (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736))) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816)))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))))) (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split z7_1136 (range_split z7_1152 z7_1168)))) (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 883 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 883 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (4439562684798837658166333722458552183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95560__k11_aux

theorem PEqualNP.Outside.V_meta_95560__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562684798837658166333722458552183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562684798837658166333722458552183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95560__k11_aux.upper, PEqualNP.Outside.V_meta_95560__k11_aux.lower⟩
