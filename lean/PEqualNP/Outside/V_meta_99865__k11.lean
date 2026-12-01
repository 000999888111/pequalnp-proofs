import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99865__k11_aux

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
def goal_92 : Nat := 0xfffff000fffff000f0000000f0000000fffff000fffff000f0000000f0000000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffffff0000aaaa000000000000ffffffffffff0000aaaa000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff000f000cc00cc0000000000fffffffff000f000cc00cc0000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffff000f0000000f0000000fffffffffffff000f0000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfeaacc00f0000000feaacc00f0000000feaacc00f0000000feaacc00f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffff0000eeaacc0000000000ffffffffffff0000eeaacc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffff000faaa0000f0000000fffffffffffff000faaa0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffff000fc00cc00f0000000fffffffffffff000fc00cc00f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffff000feaacc00f0000000fffffffffffff000feaacc00f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_92
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (16, 80), (20, 28), (20, 84), (24, 28), (24, 88), (64, 80), (68, 76), (68, 84), (72, 76), (72, 88)]
def r1sG : List Nat := [12, 12, 16, 20, 20, 24, 24, 64, 68, 68, 72, 72]
def r2sG : List Nat := [28, 76, 80, 28, 84, 28, 88, 80, 76, 84, 76, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74852896349264]
def xsM : List Nat := roots_92.map (· &&& dom_92)
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x22aea694
  | 4, 0 => 0x6fe31625
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110011000000000011001100808080800000000080808084444000000000000444400020002000000000002000200111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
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
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_113
def pairsG : List (Nat × Nat) := [(16, 80), (17, 49), (17, 81), (32, 96), (33, 49), (33, 97), (48, 49), (48, 112), (64, 80), (64, 96), (65, 81), (65, 97)]
def r1sG : List Nat := [16, 17, 17, 32, 33, 33, 48, 48, 64, 64, 65, 65]
def r2sG : List Nat := [80, 49, 81, 96, 49, 97, 49, 112, 80, 96, 81, 97]
def mpG : Nat := 0xfff
def pool6G : List Nat := [71541827133520, 71610278170720]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000c000c0000000300000003000000030000000300008000800080008000800080008000b0003000300030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(10, 42), (12, 76), (14, 46), (14, 78), (32, 96), (34, 42), (34, 98), (36, 100), (38, 46), (38, 102), (40, 42), (40, 104), (44, 46), (44, 108), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106)]
def r1sG : List Nat := [10, 12, 14, 14, 32, 34, 34, 36, 38, 38, 40, 40, 44, 44, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74]
def r2sG : List Nat := [42, 76, 46, 78, 96, 42, 98, 100, 46, 102, 42, 104, 46, 108, 96, 98, 76, 100, 78, 102, 76, 104, 78, 106]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77129262574176, 41842750808106, 77026583797836]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0f0f338ecc836dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaafff5f53d2f5f338ecc976dffeada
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11111111000000001111111100000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_92

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (17, 49), (19, 51), (20, 28), (21, 29), (21, 53), (22, 30), (23, 31), (23, 55), (24, 28), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (33, 49), (34, 42), (35, 43), (35, 51), (37, 53), (38, 46), (39, 47), (39, 55), (40, 42), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61), (48, 49), (50, 51), (50, 58), (52, 53), (52, 60), (54, 55), (54, 62), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 14, 15, 15, 17, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 33, 34, 35, 35, 37, 38, 39, 39, 40, 41, 41, 44, 44, 45, 45, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56]
def r2sG : List Nat := [42, 43, 28, 29, 30, 46, 31, 47, 49, 51, 28, 29, 53, 30, 31, 55, 28, 29, 57, 30, 58, 31, 59, 49, 42, 43, 51, 53, 46, 47, 55, 42, 43, 57, 46, 60, 47, 61, 49, 51, 58, 53, 60, 55, 62, 57, 58, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [25353849481756, 42945767087146, 42979992149041]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff800000ffc0007fff00e03f807f00ff1e3c7800fcfc19807778e2f300336ee6dbca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd493a3ffea4cffff5cf53fb37f6cff9e3c782bfcfc5995f778e2f32af36ee6dbca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 40, 42), (0xf000f000f000f000f000f000f000f00, 34, 42)] (by decide +kernel) (by decide +kernel) low_113

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (16, 80), (17, 49), (17, 81), (20, 28), (20, 84), (21, 29), (21, 53), (21, 85), (24, 28), (24, 88), (25, 29), (25, 57), (25, 89), (32, 96), (33, 49), (33, 97), (36, 100), (37, 53), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 49), (48, 112), (52, 53), (52, 60), (52, 116), (56, 57), (56, 60), (56, 120), (64, 80), (64, 96), (65, 81), (65, 97), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105)]
def r1sG : List Nat := [12, 12, 13, 13, 16, 17, 17, 20, 20, 21, 21, 21, 24, 24, 25, 25, 25, 32, 33, 33, 36, 37, 37, 40, 41, 41, 44, 44, 45, 45, 48, 48, 52, 52, 52, 56, 56, 56, 64, 64, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73]
def r2sG : List Nat := [28, 76, 29, 77, 80, 49, 81, 28, 84, 29, 53, 85, 28, 88, 29, 57, 89, 96, 49, 97, 100, 53, 101, 104, 57, 105, 60, 108, 61, 109, 49, 112, 53, 60, 116, 57, 60, 120, 80, 96, 81, 97, 76, 84, 100, 77, 85, 101, 76, 88, 104, 77, 89, 105]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [80372482972752, 76089996169312, 76060450119756, 74990890332496, 23284181651505]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa0933f5e76139a486ca46299
  | 6, 0 => 0xd61221bdab927ca7a22344f88e6157f1
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00000000000000033333333333333338888888888888888888888888888888b3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00030003000300030003000300030003000cccccccccccccccc888888888888888b3333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x425705643255432105
  | 6, 0, 0 => 0x4985706643985643981060432505
  | 7, 0, 0 => 0x4398506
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
  | 0, 0 => 0xffff00fff8003c0003fffffffffe38c00cdb739b00003ffffe00000000ff0007ffc0000003c00000fffff00cdb739b3fffc000000000
  | 0, 1 => 0xfc00e0fe07c03c0fc073c700f8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6da00ab6800280001b5524d6a5e38c25cdb739b2492bffffe84204925ff5497ffd4924123c00528fffffb7efffbdfbfffe4aadb295a
  | 0, 1 => 0xfc90e8fe07ca3c9fc173c705f8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 4 => 1
  | 5 => 8
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x10dbf716
  | 5, 0 => 0xfd0be83fbef7e3769899bd6179535b73465ad9753bdff38322e334f711bc19d1
  | 6, 0 => 0xf476c5d5cfc91526ce189fc0c3e03a50aed23dd273bf584e328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x280204000000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x6c3449
  | 6, 0 => 0x10a90c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(10, 42), (12, 28), (12, 76), (14, 30), (14, 46), (14, 78), (16, 80), (18, 82), (20, 28), (20, 84), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 42), (34, 98), (36, 100), (38, 46), (38, 102), (40, 42), (40, 104), (44, 46), (44, 60), (44, 108), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (64, 80), (64, 96), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [10, 12, 12, 14, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 26, 32, 34, 34, 36, 38, 38, 40, 40, 44, 44, 44, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 64, 64, 66, 66, 68, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74]
def r2sG : List Nat := [42, 28, 76, 30, 46, 78, 80, 82, 28, 84, 30, 86, 28, 88, 30, 58, 90, 96, 42, 98, 100, 46, 102, 42, 104, 46, 60, 108, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 80, 96, 82, 98, 76, 84, 100, 78, 86, 102, 76, 88, 104, 78, 90, 106]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [81475769474128, 15626270433322, 28648678379548, 74990368988752, 77026851311692]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef1c05751c9dcc0d14900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab11111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaaaaaaaaaaa22222222222222255555555555555550000000000000000
  | 0, 1 => 0x1540154015401540154015401540156800280028002800280028002800280005050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5426a065439606543680675432665432106
  | 7, 0, 0 => 0x5432606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff8e306606dccb90000fffff800000003ff001ffc0fc00e03e07c0fc0fc078e700f3effff1981b732e7fffc000000000
  | 0, 1 => 0xffc7f07e0fc0000000380000fbf03f8718ff0c1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a9a93546f8e30e62edccb9924afffffa00452497ff401ffcafc90eabe97d4fc9fc178e705f3effffbdefffbbf7fffe5595b2ae4
  | 0, 1 => 0xdbc5505a0ac024904a388154fb603e8718fa0c1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 5 => 2
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2ef312840bd0de45
  | 6, 0 => 0xef1d8f74d37497c9a17fd5a883f0f7ea77c76deb14e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x400002008000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4
  | 6, 0 => 0xea2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 42), (11, 43), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 28), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 49), (33, 97), (34, 42), (34, 98), (35, 43), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 46), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 49), (48, 112), (50, 51), (50, 58), (50, 114), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (56, 57), (56, 58), (56, 60), (56, 120), (64, 80), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107)]
def r1sG : List Nat := [10, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 33, 34, 34, 35, 35, 35, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 48, 48, 50, 50, 50, 52, 52, 52, 54, 54, 54, 56, 56, 56, 56, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75]
def r2sG : List Nat := [42, 43, 28, 76, 29, 77, 30, 46, 78, 31, 47, 79, 80, 49, 81, 82, 51, 83, 28, 84, 29, 53, 85, 30, 86, 31, 55, 87, 28, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 49, 97, 42, 98, 43, 51, 99, 100, 53, 101, 46, 102, 47, 55, 103, 42, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 49, 112, 51, 58, 114, 53, 60, 116, 55, 62, 118, 57, 58, 60, 120, 80, 96, 81, 97, 82, 98, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [29752502537244, 78233086077536, 48611096998172, 78297642913888, 82528251433036, 75957154308688, 49577061915697, 82632071995434, 81475786317136, 82528737976396, 42997306694698, 23284214026780, 61878049591392, 42980935225393, 80371979787856, 78258855750240, 15626287272220, 15626287276330, 78259506925644, 55298093306976, 78297911353424, 23283675376156, 25353849744924, 76090029855328, 82657586991180, 78259256189004, 82695756075104, 74990385700176, 78164366531664, 28648695222556, 27682327646748]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 23
  | 6 => 153
  | 7 => 983
  | 8 => 645
  | 9 => 51
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf862e381f07a60caec329621dda06390d4d8a2ebc9440f8dbf0b07dcbee6b724b7a8185a9af7e0ce7a3b588773eae4ba638153df5e2513dc5a561dc84603bf8e44f56c2f3505db8b1f19ee2f12e8cb420931c45905355baa01341039
  | 6, 0 => 0x5cb01ed05a5bf79959a5aa9f59982c14539d6ea552bdff345257630851585f3c5020e9854cab511a4c134c584bb4ebee4a9641134a219f004a0fcbef492fe527476d21454768dbd446fb06d34533084943c74bcd42c89ff53d4b18ec3d374c243b305d4b3a9caae63815f43f3701c371340cab3d3392cec03339bb6432672293319ed99730ed271f2f6d6d2f2e3029a42a696e73289b413a2515f7d62429213d231935e7230c307d22a053791fc9d74c1fb5c04e1f8b19051f5d135a1db308541da1e4681d82b7971cd5ff501a459300185ec5d517f6bf5a14e17ac9148a74ab1488676d13d3276a10ded3410e8196730dbf0bd60d12fe760666515405730ba2
  | 6, 1 => 0xd12d4ba0d011cb74cfb8b818ce180f3dc959d2ddc6b51fbbc49045ebc3112df3bfb04891bead7b2fbddcfae5bd3ab87bba4c305ab96108cfb8cbbc53b8107b46b66d00f9b488e2a2b11d3c8db0ce0833ac7e1ecbaaefd9a5a85647d5a6a896c7a63297b5a5a863bda5617125a38cea23a2599b23a0ed78729f2ba6ee9cdd93839b54eea79b41bff69a49ac6597d78af396a92cb6951fdce391461408904066af8dea71bf8cf978fa8cdb9e198a02b79e89485fe888f9718784479949826f775f7f9929d37a54795378de078778a9dccd766e88ec754df3427336413b6fa82ea26f391dc86e1dde7066b5462e66202a5063436ce06301649a62a5c29061d8e772
  | 6, 2 => 0xfdcaafb1f806631af5ccfb91f59db788f510c204effc5a7fef3cfbe8ee3ac806e913a929e843fca1e704dad0e639638be51e665ae34ecbd4e2eca68ce0464881df4548b4df195bbad9cc54e7d7b66c38d7861b7bd71ba79ad575e3abd41316e5d3d1098d
  | 7, 0 => 0xfc36dc60f7b6c2c0ed0b87e0e6fa2b50e617db40e150fb00e0908ff0e07e7d70dfd8ba00df55ab60d783e9d0d5877940cf7b12d0c4aed7e0c33e2950c28d4270c0893570bfe21200bf9b80a0b9faaee0b6c7e5f0b4e86960b37ca880a8a9ccb0a56a2dd0a35e04f0a0e188609e8b8d709d4292b098f4acd097a6621090bc3260909518d089a90f10891d3ec07bd2048079d593f06f3af7a06d0221406c574c40679547206477c680635cb10062a64c905e4fe5e05b0d54a058c07d8056c0a5805382aab04cf7e76039d893d0390d2f9034829b802af43b60217769f01f15b0201dd0ad4016d22d900eb1ce200e7463600dc2c9a00cb95c9008cadbf006f4674
  | 7, 1 => 0x1f39f1401f384a711ef403fe1ed15e401ecde0ce1e545d791e40051e1cfaceec1cf746f51c9097a41c1b4f211bf5e1041baa94c31b890c551b591b101ad7126d19e8065319ba78231973fc4e1946ae23191fe157191b9f8b1917860918ed872a18e70073188bb0621874ded0179f56e0175e0d31174d79111749f11a173fb09717282c8717115e69170455be16a2df84166030cc165248d9163d2d17162304d0160187df15c96317158ea45c1528c2071479277d14415da41406477713f61b8c13cca60e13b7452f13870ab21385109f1364e40d13608136134b066a13271eb912a50708123acfc011925abc1184775f10910cca10820ec21067e67b1066cc86
  | 7, 2 => 0x2ea2529b2e450da42dcef4e22d475e712d4537f32d13142b2d054bb12cfc5ec32cf1b2a32cc663a72caedf972c9b14692c8965cb2c4f33532c09cb8b2bffecee2bbc45752b8dda0b2b895bc02b51879f2ab607552aaf75172a6230c029fb7a3429e3487529529a61293bf0c228ef72ff28e7344628c575b72891e9e2288365da2875e74f283efa69282aaa3b27e6dd3527d81af02774b6b72757f5d6274327e32738bc49268b5817267a268c25bb388b252081eb24fb6460240f7bce23daaaca23ba3a9923977c0c2303c0fb225700802239875a21f97daf20dc0ae720d44a15208cfc25207819f82014f6c61febdaa21fdd55ed1fcad10f1f989a2d1f732c10
  | 7, 3 => 0x3e85e9dd3e8150a83e5784fc3e4078ba3e16d9033e1573a43e0804df3d6d90453cdabede3c9cdd8f3c58ab683c2e3a943bac22e33b80d3a53b41eb9b3ab1f0823a7bb9cc3a6769953a53e6de3a04e49639f3234e39886664395d73d23935733c390a1faa38087fa737dc1a5137ccf3823760f95236b585e2366f70bd3652973f364a855435fff72035fecd0835d2ac5934fde58b3498c889347ab70e338cd1a73315346132c0a69f32c06a0632988ce5328181fc327dfa05325632be32385ea93207558931df1fd53193c22031837dcb316ec9ce31699b5031400f6730ff640830ed271f30e7574830c1874830635d303058dfd1300dcf042fc3c1782f360500
  | 7, 4 => 0x504b4d284f2f8ef04ec64ed34dfdcfab4dab52544d9dd3c94d974eeb4d85250c4d65dc454c37c6724bc468224b9524194b8645984b6671c54b6418664b526d134b4903c74b1d24574afb74aa4a88a2ee4a77870c4a43093d4a07da00496638ed48be5a6148471d1647d8c0a347d4fca94784e905477182ed46f04e6046dbfe32462bf69345ea104045da05c445c77e76459b451e44c5664a449dfa5c449aec0f44902830446036eb438943f4437e87c5432f857d42c0cfc5428bfec1428814b942608009425cbab84234e4024213fc7641f4a30541ee1c4e4194240f40b0f8cf4094529b405f465d4058f17e401a289b3fe026c93f4384b93f0b15ba3e9706b4
  | 7, 5 => 0x641ece3e63a10d9562fa3f2962e9a1cf6204a61d615f3449610e0eaf60c1d9315feaad155f80e1005f7e4f5f5f57bf115e0501665de5ef405d9a97c35cc82cfa5c6f06355c69f2f15c5e68305bf9ce315bb5aa935bb1de6e5b8875b95b4e31865b21f82e5b0e71645ae63bb05a9addfb5a7aa1765a25d20559053ad558b6388d5834936258261b2357d72cc257ba3e1f57896fd056bc9d16563011c755e5f96d556ef3b35566d9d955451b4a5496ff665482070e5473a4ae5462dc165340ee3e533f520a53327ae7530a146a5302960f52f4068052ef5b5751f3d5ae518a81b5517d032a5171bdfd515785b55149e0dc510786b550d842ac509c515d506eadc5
  | 7, 6 => 0x7318b350726aa55e71f0a60171d4fb06716ac3be713c407e7137565e70f0696570e4d45270dfdc7e70d40c7e70abd6ca708c04e0705a60a2703d20ac6f6e1e206f41c2ea6ece9a516e93a4626e6c0d696e1912456e0f47026dbf22546db19ede6d71e4736d309e626cf2899a6ccbae7c6c27a52b6c195e656bbb4ebe6b12ba756b00f63b6a9519376a714c586a4678106a32a9e26a1f7b3169fa57be69e6285469cc24196931d8966921447668c8312968b92df768afb5526884795d6861f1276809bf0f67886c836782860067501ccf6747949567429e4466c92d0466b5462e665c32d2662be2156606f8f365a3f96a6599a71c64e4a61b644c9915644556d4
  | 7, 7 => 0x880cee8687ef607b875cc5a7875bae168706894b86ee368186a5779886a47f5d8644defa8611d76785e076a28496e31e848f9194847892e48469c0f984554d6183fa475c8395fa12834dc402828dfe7f822613d181ee2d0a817ed132812d36fe80b9fb4580b98857805082fa7fabc36e7f63ac617ebd748f7eb5b3787e9f91a07e4cf1817e0913087de8f39d7d6c15fc7d4e079d7d4adfec7c1ca7b17c0960437b8cc1427b6994847b3f20127b0d64677acfa6757a9564a57a5ea1907a2af7e77a1d795c7a12c5ce79f31e1879cd94e07994591678bd42bb7868339676edce1f76e9c33b769aab2775ae762f7567283f75524612751052f074ffc07c74048e98
  | 7, 8 => 0x9a383f6a9a1ae87b99c2e0bf99beb85e9980fa6c996a544a995e68a2993a6305987ee8d79871d74898203fea979656a29725890997202e20971b8fdd96cecf1f96c8486896c5f82596c38503966ae86f965f42d8965daa8996416d5295d7360a9592daf6957f394194c26a999408121693ff3e4593b112c792a0c6cd92869e869274313991bbdcff914ecec69110daea910866ae90faa97290e33b3890b53a499094177790864efd9033c7bb90243caa901c17b58ffa59268fd751e68f4736618f212ce38f156fc48f0e14ce8d8b366a8d4c72af8d1a424e8cd964bb8c70764b8c54985a8ad8f92289dbd85389bc114a8972a068896ab4c888856b3a8822531b
  | 7, 9 => 0xa9cdad30a976ade1a93d9ef2a92d2baba8b2df49a8aa1022a871e4ffa85d9abca82b1c4ca7e5dc3ea7dcc229a6d67604a664adcfa6572f44a651fbc7a641fffca5f962d5a5ecd2b1a5eb437ea5b63417a54b9c4ea54a5713a4d3afe8a4cde5cda3fbf24ea3f43a8ba3e230dda3248fb8a3120dc9a2d4b0bba2d128c4a2c6791ca2a366f8a26a4718a209c314a0c97d86a0801229a0731584a00738809fee25ea9f25729f9f1ea91d9f01d6f19ef5815a9e9673539e4b06549e1e2fe69e176ecb9d29df2c9d1992669d12b76f9d0baa739d020e569cf5ca789caf28c39c89ed749c5cfa4a9b7673659b11dea19b02a3d69afabf3e9a8db0ae9a552cae9a3e7239
  | 7, 10 => 0xb8f8d12bb8d43dedb89a4bd5b8016024b7f16464b7d46b43b7437d1fb72f2cf1b6b78094b6925245b67ec999b665f7e0b63d3effb5a3bbd3b59682bdb57cd63cb55bb435b530286ab4e035c3b4d2b738b3dd09e5b342f0e3b30ac071b2e2f42eb2df2d80b2c32d25b2b322e4b2b0923cb22c870fb1152b8ab111bd77b0d173beaff5525cafe89d7eafc067caaf9d1730af9c5338af8f98a5af750a15af2403bcaee51bb2aeb9cc74aeb1f0d4ae34a141adfba401adecdff4adcaaea9ad97e07ead977fb2ad5428b2ace5c93aac9d4b7eac92ea60ac5bd2c7ac523555ac1622fbab951a5aab94e7ffab05ec51aa9420a4aa8805b3a9f41e6da9f31830a9e134e3
  | 7, 11 => 0xc8a88f48c8425451c7f8bdcfc7f61b65c72e71cbc6e41e55c6b7e4fdc67ed741c6582877c5fce653c5f95e5cc5baed76c5ba0898c56630fac537b917c4c73bf0c4aab6ccc47b72c3c42598aac403ad38c3b68ee5c3a8c66bc39b3570c395c9b0c2dee86bc21db6f2c1feded4c1dcdf04c1af5cdcc19d0f9bc19b8a6cc18604b2c15ab574c148890ac1275bc5c11b9b0fc10ce92dc041c7fec02a43eebf852fe2bf4c849dbece5cbabe86551cbe4ea189be2ad96ebdfb7090bdd6c696bd62e0cbbd188341bc62989dbc5c52a1bc21c0afbc18d9d7bc1796e1bbc40b66bba7e2a8bba71e6fbb8dba61bb3b416bbac6341ebabe8c3abaa00935ba7e2584b92bf076
  | 7, 12 => 0xd90c5cb6d895c88ed871370bd82b1f97d7c0e84fd7b888aed7992954d78591e4d7626a25d74b9fccd72631afd6ecf6dfd61ca357d6076318d4fca1f7d4f3ebffd46da0e1d44bf036d41892abd40d082cd3e51f19d3e467f1d27dc9bcd240b5b8d2306997d1ef8b61d1b12bfdd1a91410d1a49f92d16d7dc2d153557bd144a0a0d12b906bd0f9b3c2d0a2f2ecd06f4d7cd0298d22cfc95142cf8fac33cf38cdaacf007eb0cefcf6b9ced644e2cebd4ff2ceb75b5dcd60abc0cd3bdc62ccf20270cc88d239cc057ca9cb7526edcb67d928cb214f4fcad1201bcac3a190c9f7080bc9ca8099c97b1a82c97a315fc963e4c0c9586994c945605bc92ddc4bc909674c
  | 7, 13 => 0xe7afec39e7962871e776c717e70ad82de70a1c46e6e36db4e69800b5e5eb0704e5d3c32de5b081b9e592816be4c54533e4ae3a4ae485ba91e482eb0ce457fac5e3e840e8e3e02e5be36fac04e36f4b14e36622a8e32cc6bae31ab5a9e2a2270fe2690cf4e267e2dce2443485e243d4c0e2269ec9e21090ece1db59c8e13de105e0f8803fe004a74bdfbe9c6fdf565032df3fcc79df32c877df0681a5deea97d0dec6529ade50faa1dd749ccbdd5f9754dd455094dd0fc000dc40dd8fdc198727dbd68303dbc2816ddbb721d9db33a2eadb2d59dedb158bf6dad3b4f7da6bb2b7da576289da4d867dd9ec8cf9d9c529f5d9a827dbd969bdaed9657497d92f797b
  | 7, 14 => 0xf87c622cf874c9fbf8181ea7f7cd2e3af7aedcd5f7a0f4e2f785e04af770fe1df74cecf1f6be1b59f68f79cbf67c0887f64a262cf642f83df5843789f5353541f4dc82a0f48dc47df3f3b311f3e928d1f3897bc9f2f19ae5f2d50014f2967310f264f621f1f6f122f1e5d68df1b5788ff0ffd9aaf0ff7253f0c0c958efeb3a30ef7bc3b0ef57b508ef237065ef189e53ee9d5c85ee937b89ee5c41c7ee465d36edb1d2a7ed828e9eed7f06a7ec90c38fec809f2cec6d7210ec6072d2ec319ce4ec0c0acfebfa5a3aebf694d3eba35667eb5f082aeb05faafeaca10f1e9d2a346e9a35f3de99c96b3e8e23e30e8a85c02e84f7ceae84acca2e81538b7e7c77049
  | 7, 15 => 0xff8ace07fe50734cfd942647fd8d0b63fd75bc15fcc3a50afcb41cb0fc821ce0fc6db308fc6a6169fc5978d2fc34924efc2a0446fb9fd784fb763187fb2c27e1fb0291e7fae01976fa73d564fa663212f9573119f94729aef8b68fc1
  | 8, 0 => 0x1bcad3701b7a5e6c1b37b0251afe2ed51a69146e1a512f1a19056fde18d249fc182316f117d0b1b817beeb92175364fb168f19c1164f3e281634e8be15ecdf7b158a5a4a14e4c63813f1825713e03d4013b9b29913b0aa6913a622901398ef50133beb4813172ba7127e0843120d0f3e12034bf411aa665d10cf47f7100ddd37100673930f6354fd0ebf39420ea2ab780df8ccb50dc84fe20d7d6c860ce9471e0c96cc030c7be21b0c51f0e90c3965cf0b0609310adca4e30aa809520a7b81a90a79ceff0a6e173a0a1fa6d609597507085d45d508132e7707778738072f7f9a0703f3cf04e2615e04c0635404782a1603c5ab72039fa6b502c61e3b01701e9d
  | 8, 1 => 0x360b263135a63ddb3539ee0d351f28e735099d5034ee810e346eef693415ef4933fa8a6f33c6600133af252d3380ffa7333debc032d3b47832624d2e326090e2316461b030f8a76830be63352fed1c872ee480802ecb0af82e8161812d964cd22d9095e52cfa0dc62c54b4db2b7606152adb030f2a92cbe42a6571862a4383fa2a23fcd82a134ad9292cd5a028e43b1e28d33cda2770017726c7b76426bb1858263c19f42629e4ba2603f20d25b8ea7e258b089325050bbd24582c8423d4433c2276c64522643afd224ab55921fceae32192b39b211ed87820d44a151f7a0c981f598dcd1ec5cdd51e9031351d48f2521cf51ab41cb620801c4f95081c439780
  | 8, 2 => 0x4ea4dd984d8b8bdc4c976bcf4c39fd774c197ce34beff0934b9cd3284b7de2204a80849f49e3d24e4982a83a4974c04748c49ed04881287347fa03ff47aa86504763d5124747e7a84745eed147311ff74729fcca46b54ddb46a7880d460f732745c77e76455d472e454ab35b451c491b44cc331244a1f912446905d6438943f4431145a44210a9cf416b83fa412b806d4129e34b40bb7374407127ea401a289b3fa2db913f565a033ee651823ea9d6383e70b6583e26646d3d4090303ceb48163c9cdd8f3bef7fd43b772aa23b6409d33ac240543969f3d6394fb8b4394f079338b598033842a06a379bce5137933a5537839df33758d8c136c21e2336703f89
  | 8, 3 => 0x668492776633c4bb65ac0cb865a3f96a65a07173655ad617648b31c763e72fb762fb68196256236e61da8d7c61c4ca09617056346151ec7461437d3a60de9ed75fe8db155fd157055f4c0a025f2c42f95ed814615ec4e5225e76f40d5e46c38d5e39d9dc5e10b92b5dd1ec855d2be6265d220a4f5cf92bd15ccd19515c5e68305c2d37a15c09abb45b4e31865b104e755b0107145abc8ed05a659f515a3189ca598a107858afec95582b812f581c4e6f57fe302e55802c59555817c955229a35551bf51d52ffcd5b52f4ce4052c7434052bb119b52877815520cb61851b693ab5184b15050cbe8454fd860234f3dc68f4f23b3f54ef8d9b44ee79c974eca5aec
  | 8, 4 => 0x7b6994847b4f81ea7b2665c67b0410d47a72d5957a4f05177a4a86af7a12c5ce79fe75a079eac4a479925e63796de2c7790c87ae781bbe88781b5a2d7761408c771805597703944875e3473375ae762f75a33844756a51b374a1af3c7433b9e773f2d57473d6544573c806ee739aba4d737e3fee7265fc27724be98d71219ea5709007b36fbcfbd86f18262b6efb5b9c6ece9a516e9f6f316e6463096def1a866deb298d6ddf9bf86ddf391b6dc9ac696d7021b16caaddd26ca5b7746c3fb0cc6c2af9786bdfc9916bc50eb06b6945db6aef6af06ad2bbe86aad1ab569a020e9698745fb692144766865a0126810f87c67f6d03567c38335679d2e7c66a00faf
  | 8, 5 => 0x9430861d93ef512a9258643392251e7692239134916cbbed913ca0a89117501e90bb5efa9016997d8feaa4688f76f72b8f532f108f07ff298e70a8f48e446f9c8ca426748c39ef2c8c27b2438bf9ac1f8bf8ef468bd8affb8bd5dd3d8b313f378af699a08aebb8cd8abc432d8a59084f897f98c8891d8b73890870db88895147887fc317878f7c00873abcfc873a781286f6d09986df1b5f86b12f5d869920c38679d8ee863e8dca8494356b846c584a84554d61843c7a358429fe238379858d8319792382af41db82912c5380bf2f2980761e008059a2527ee6df907e439ce07e29b6107e29734e7dbe67387d6c23487cc55b347be7163e7be224367be06ce0
  | 8, 6 => 0xaf3dcd76aea6f46eade478c5acf5c393ac857047ac4113c9ac0707d9abd6dc81abb93d63aba938e9aba72f48aaab0016aa83b7faaa085ec7a990779ba90a9eb1a8a06769a7325707a6ca2c42a6c36e48a69ea38aa693bdeea676e48fa641cd3da6132c8fa5131d6fa4dddfcfa381d7eaa35d48d6a2dc573ea2ac0e11a22ad984a1227608a0580e3aa01ea3699fdffdca9f7083209d9b0b2d9d7dd3be9d68ef7e9d5b548d9d4346a79d1ccf2c9c702a6a9c5450049bdba5659ac5a49b9a24df759a1ae87b99f3538199eba47299d191d898a02c339856c76d980b9786976f1083971b78fa971b0b0c969dce7695b644f09579d74f9535e3b295244d06943c37c0
  | 8, 7 => 0xc9dc7472c9c2ec3ac963e4c0c95ae30ec949d226c8f9ad78c8056c20c78ef939c6160ec4c5abd77cc5abd254c57e8c6bc520b378c4c3a943c42f1e97c3b68ee5c3a8c66bc39c7c4bc397ce49c35c2706c33e8f23c31a71ffc24a4dcbc1d0a481c1c7c6d9c1666d39c068b8e9c01f313fbf92edb9bea0b357be9151c1be3cff8dbdfb7090bceb6dddbc99bf6dbc61b383bc25a7b5bc234ea6bb4b2d4bbad4500eba7e2584ba5dd02cb9a9397fb917cd8fb8a6039ab89cf869b7f3667ab777c4cfb7304f88b6ec6992b6e81122b6d8d75bb6b87180b68da774b574d8fab38bd90ab36f1e86b3294770b2f97e81b2eae545b2716118b12b8a76b0ba412eafe6373a
  | 8, 8 => 0xe6dd75bfe6666fb2e65117a9e646e807e642a797e60659a2e605e7c2e5d309aae5439b84e4ee52bee3db6be9e267e2dce231d891e2079320e1e9a166e19a597ce17f6a1ee05891e7dffc3c88dff6d8e6df7e4a35df632782df333469deea97d0ded08536de2863bfdd836026dd2676c2dcdb46dbdc400327dc3c4b8bdbed03a1db9cc1d4d9d02d79d92f797bd90dbaecd909a4cbd8bf007fd886ad6cd76b586dd7575791d744e4e4d64c5e49d56a2110d54d50f2d513864bd422d79ed4029aa7d3261dd9d303e22ad2244e5fd2093797d134612bcf7e006acd75390ecd3d5fe9cce12fcccca371dacba16045cb9ed109cb10881bcb078035caa8a944c9eba3e0
  | 8, 9 => 0xfea82cddfe1aa226fdf39789fde618fefd6648a9fd22c8dffcfd74c7fc53be82fc519ce6fbd7cab9fbb7c077fba678c4fb8c9ad2fb615ed6fa7fc083fa3b72c5f9073b8ff81e769cf7cd2e3af7705476f65271f2f5fca222f5d284e5f589f083f52ca743f4e5aef1f4d26aa8f4a87c20f498f3c6f43e127df43ab31cf2d80fa1f1b3c92ff1714c2bf1551f9cf0fa02bdf0f93e04f0c94cbff0af7675f09d6ea6effe5403ef7f5168ef56e089ef463ff4eeeb9debeee682d4eec995ddee5db8d9ee573222ee18f3a5edaebc5ded87fde6ec06ed34ec02065ceb6e52dfe9c11186e955a311e8a34a82e8975068e86b9dcae81538b7e7b46f4be7ab016fe7a23e5e
  | 8, 10 => 0xffdd1f43ff6babe3ff350b83ff27f417feb4916a
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa11191f4904481bd8e70a8f485e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b0251acd78dd19d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000faaa0000faaa0000f000f000f000f000f000f000f000f000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000faaafaaaf000f000faaafaaaf000f000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 1 => 0xcccccccccccccccccc00cc00cc00cc00eeeecccceeeecccceeaacc00eeaacc000000ffff0000ffff0000ffff0000fffffffffffffffffffffaaa0000faaa0000ffffcc00ffffcc00eeaacc00eeaacc00ffffffffffffffffeeaacc00eeaacc00eeaaeeaaeeaaeeaaeeaacc00eeaacc00ffffffffffffffffcc00cc00cc00cc00
  | 0, 2 => 0xfff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000cccccccc00000000eeaacc00eeaacc00eeaacc00eeaacc00ffffffffffffffffffff0000ffff0000fffff000fffff000f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafeaacc00feaacc00feaacc00feaacc00
  | 0, 3 => 0xffaaff00ffaaff00eeaacc00eeaacc00ffffffff00000000eeaaeeaa00000000055505550fff0fff055505550fff0ffffffffffff000f000faaafaaaf000f000cccccccc00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000ff00ff0000000000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xaaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000eeeecccc00000000ffffffffffffffffaaaa0000aaaa0000ffffffff00000000aaaaaaaa00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc055555555555555555555555555555555ffffffffffffffffaaaaaaaa00000000
  | 0, 5 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffccccccccccccccccff00ff0000ff00ffff00ff0000ff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffcccccccc00000000
  | 0, 6 => 0xcc00cc00ff00ff00cc00cc00ff00ff0000000000ffffffff00000000fffffffffffffffff000f000fffffffff000f000faaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaa00000000aaaaaaaa0000000005550555055505550555055505550555ffffffffffffffffccc0ccc0ccc0ccc0f0f00000f0f00000f0f00000f0f00000
  | 0, 7 => 0xfaaa0000faaa0000faaa0000faaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00f000f000fc00fc00f000f000ffffffffffffffffff00ff00ff00ff00ffffffffffff0000ffffffffffff0000ffff0000ffff00000000000000000000ffff0000ffff00000000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xffff0000ffff0000fafa0000fafa0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0faaaf000faaaf000faaaf000faaaf000aaaaffff00000000aaaaffff00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa000aaaaa000aaaaa000aaaaa000555500005555000055550000555500000000000000000000aaaaaaaaaaaaaaaa
  | 0, 9 => 0xfafafafaf0f0f0f0faaafaaaf000f000ffffffffffffffffffff000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffffffffffff000f000f000f000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffffffffffffffffffaaafaaafaaafaaa000000000000000033ff33ff33ff33ff
  | 0, 10 => 0xffffffffffffffffeeaaeeaaeeaaeeaaffffffffffff0000ffffffff00000000faaafaaa00000000faaafaaa00000000ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000555555555555555533333333333333333333333333333333ffffffffffffffffffffffff00000000aaaaffffaaaaffffaaaaffffaaaaffff
  | 0, 11 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ff0000ffff0000ffff0000ffff0000ffffffffffffffffffff00ff0000000000ffffffff0000000000000000ffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00faaafaaaf0a0f0a0faaafaaaf0a0f0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xf0f0f000f0f0f000f0f0f000f0f0f0000f000f000f000f000f000f000f000f00ffffff00ffffff00ff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffccffccffccffccccccccccccccccccf0fff0fff0fff0fff0fff0fff0fff0ffffffffff000000000000000000000000ffffcc00ffffcc00cc00cc00cc00cc00
  | 0, 13 => 0xcccccccccccccccccccccccc88888888aaaaaaaaafafafafaaaaaaaaafafafafff00ff00ff00ff0000000000000000000000000000000000cccccccccccccccccccccccccccccccccc88cc88cc88cc88f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccffccffccffccffccffccffccffccfffffffffff0f0f0f0fafafafaf0f0f0f0
  | 0, 14 => 0xfc00fc00fc00fc00fc00fc00fc00fc00ccccccccffffccccccccccccffffcccccccccc00cccccc00cccccc00cccccc00ccccccccccccccccccccccccfffffffffcfcccccfcfcccccfcfcccccfcfcccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ccccccccffffffffccccccccffffffff
  | 0, 15 => 0xffffffffffffffffeeeecccceeeeccccaaaaaaaaffffffffaaaaaaaaffffffff00000000000000003333333333333333aaaaaaaaaaaaaaaaaaaaaaaa88888888aaaaaaaaa000a000aaaaaaaaa000a000ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00fcfcfcfcfcfcfcfccccccccccccccccc
  | 1, 0 => 0xaaaaaaaa88888888aaaaaaaa88888888f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaafffff0f0fffff0f0f0f0f0f0f0f0f0f033003300330033003300330033003300ff00ff0000000000ff00ff0000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 1, 1 => 0x55555555fffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaafafafafaf0f0f0f0aaaaaaaa00000000ffffffffffff0000ffff0000ffff0000cccccccccccccccccccccccc00000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 2 => 0x55555555000000005555555500000000aaaa8888aaaa8888aaaa8888aaaa8888cccccc00cccccc00cc00cc00cc00cc00ffffaaaaffffaaaaffffaaaaffffaaaa55554444555544445555444455554444ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 1, 3 => 0x555555555050505055555555505050500000000000000000ff00ff00ff00ff00fffffffff0f0f0f0ccccccccc0c0c0c0f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f00000f0f0000ff00ff00ff00ff00fc00fc00fc00fc00cccccccccccc0000cccccccccccc0000
  | 1, 4 => 0x5555555555005500555555555500550033333333000000003333333300000000ffffffffccccccccccccccccccccccccffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffccccffff0000ffff0000cccc0000cccc0000000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000
  | 1, 5 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f000f000f0f0f0f0f000f000fffff0f0fffff0f0fffff0f0fffff0f000550055005500555555555555555555ffffccccffffccccccccccccccccccccffffffffff00ff00ffffffffff00ff00000000000000ffff00000000ffffffffcccccccc88888888cccccccc88888888
  | 1, 6 => 0xccffccffccffccffcccccccccccccccc000000000000ffff0000ffff0000ffffffffccccffff0000cccccccc00000000ccccccccccffccffccccccccccffccffffaaffaaff00ff00aaaaaaaa00000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffff0000ffff0000ffaa0000ffaa0000000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 7 => 0xafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00cccccccccc00cc000000000000ff00ff00ff00ff00ff00ffccccffffccccffffccccccccccccccccfafaf0f0fafaf0f0aaaa0000aaaa0000
  | 1, 8 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffff00000000eeeeeeee00000000ffffff00ffffff00cccccc00cccccc00f0f0f0f0f000f000f000f000f000f000cccccccccc00cc00cccccccccc00cc00ffff000000000000ffff000000000000ffffffffffff0000aaaaaaaaaaaa0000
  | 1, 9 => 0xffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffff00000000ffffcccc00000000000000000000000000000000ffffffffccccccccccccccccccffccffccffccff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 10 => 0xffffffff00000000ffaaffaa000000005555555555550000555555555555000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff33003300330033000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00fffffffffffffffffff0fff0fff0fff0
  | 1, 11 => 0xff0fff0fff0fff0fff00ff00ff00ff00fffff000fffff000fffff000fffff000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ccccccccfcfcfcfcccccccccfcfcfcfcfafafafafafafafafafafafafafafafa0000333300003333333333333333333333333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 1, 12 => 0xffffffffff00ff00aaaaaaaaaa00aa000f0f0f0f0f000f000f0f0f0f0f000f00ffffccccffffccccaaaa8888aaaa8888f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff33223322332233223322332233223322ffffffffffffffffffffffffaaaaaaaa
  | 1, 13 => 0xfffffffffffffffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c03333333333003300333333333300330000000f0f00000f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0cc88cc88cc88cc88cc88cc88cc88cc8805050505050505055555555555555555000000000f0f0f0f000000000f0f0f0f
  | 1, 14 => 0xffffffffffffffff5555000055550000aaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff000000ff00ff00f000f000ff00ff00f000f0fffffffffffffffffcfcccccfcfcccccaaaaaaaaffffaaaaaaaaaaaaffffaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 1, 15 => 0xff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffccccccccffaaffaaffaaffaacc88cc88cc88cc88cccccccccccc0000cccccccc00000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0cccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 0 => 0xffaaff00ffaaff00aaaa0000aaaa0000ccccccccffffffffccccccccccccccccaaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaaaaaafafafafaaaaaaaaafafafafa00ff00ff0000000000ff00ff00000000ccffccff00000000ccffccff00000000
  | 2, 1 => 0xffffff00ffffff00aaaaaa00aaaaaa0055555555555555555555555500000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaafffffffff000f000f000f000f000f000ffffccccffffccccffffccccffffcccc
  | 2, 2 => 0xccccccccccccffffccccccccccccffffff00ff00ff00ff00ff00cc00ff00cc00ffffccccffffcccceeeecccceeeeccccf0fff0fff0f0f0f0f0fff0fff0f0f0f0cfcfcfcfcfcfcfcfcccccccccccccccc000000ff000000ff00ff00ff00ff00ff000000000000000033333333fffffffffffffffffffffffffafafafafafafafa
  | 2, 3 => 0x55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffffff3333333300000000fffffffff0f0f0f0fcfcfcfcf0f0f0f000000000000000000f0f0f0f0f0f0f0ff0fff0f0f0fff0f0f0fff0f0f0fff0f0ccddccddccddccddccddccddccddccdd
  | 2, 4 => 0xf0f0f000f0f0f000f000f000f000f00000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff00000000000000005555ffff5555ffffffffffffffffffffffffaaaaffffaaaaccffccccccffccccccffccccccffccccffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 5 => 0xccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffff55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ff0fff0fff00ff00ff0fff0f
  | 2, 6 => 0xffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000ffff000000000000ffff0000000000003333000033330000333300003333ffffffffffffffffffccffccffccffccaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 7 => 0xffff000000000000ffff00000000000000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffffffff00000000ffffffffff000000ffffffffff000000ffffffffccccccccffffffffcccccccc
  | 2, 8 => 0xffffffffffffffffffffffffff00ff00050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee
  | 2, 9 => 0xf0f0f0f0f0f0f0f0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa00000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0
  | 2, 10 => 0xfffffffffffffffff0f00000f0f0000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00
  | 2, 11 => 0xfffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f00000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff0000fffffafafffffafafffffafafffffafa
  | 2, 12 => 0xfffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeee00ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00
  | 2, 13 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x832010c01540003010502e055000082c010a81540004018080c1450000c26120004540003010400c0550000c04010781540003010181c0550000c0200068154060206018000560000c0406058154000301018140550000c0406048154000301004100550000c0e0600015400040180802005
  | 5, 0, 1 => 0x301018102050000c04060f8154000203078100550000c04000e815400020b070360550000c04010d01540003030501a055
  | 6, 0, 0 => 0xc0416008000ac03098080c0017015c00030b0b4302c02b0000616130501a0560000c0416008ac0ac00010a84c1808815800030b004300d02b00006020b050520560000c00110b8340ac030105818060c015c0000018080c1402a80006020b098502460000c04060789c0ac00010584c2512015800020b018362302b00006020308842056
  | 6, 0, 1 => 0x1006020308822c00018080c0808815800021306c463802b000060203068420560001006021a01800c00018080c221981580003030005c0d02b00004061b8446c056000d406021a0000ac00010580c1519815800020b0982a2002b00006020b070300560000c0406000c80ac00018080c3108815800030b0c0302f02b0000602000b82e056
  | 6, 0, 2 => 0x82c260f0200ac0001808780614045800020c818303302b00008020b09836236000080c00170d80ac000184c2c120c0458763501018001102b80006020303c5c0560000c26060004474c0003000220d1b01580003010044c0002b000061613060223960000c0c0f088340ac000105802181b01580002000442e3602b00006021a01810056
  | 6, 0, 3 => 0xc0406001080ac000200c04060d0458000301018002c02b000060203000820560000c04161302040c00010181e111b01580003010f0021802b000060203068660560000c04061109c0ac000200c0406001018000213054663802b00006020b0983e0560000c043f030000ac00010587c18088158000301018002002b00006021e8ac22056
  | 6, 0, 4 => 0xc0406110b80ac00018082c26050158000301018342702b000060203044900560000c0c22088340ac00018588e18230158000301048001102b000060222818000560000c6806000340ac00018080c08108158000301058021802b00008030101800216000584c1b220340ac00018080c002181580003010040c0002b00008020b0982a336
  | 6, 0, 5 => 0x1d80c2606000440ae3501808980008815c0004018080c0808b000000301004000550000c0416030500ac000101844111b0158000301018103302b00006020b09816056000086806000d80ac00018589618088158004a0b098301102b0002c260d88c1a0560001006020300066c0001808920600015800020b06c462902b04c04161306c46057
  | 6, 0, 6 => 0xc0416009480ac002880c04060404580003010980c1402b000080301018002760000c04160c0740ac00018180021068158000301018342e02b0002c260a8cc1a0560000c0c00280340ac00018082c4f0c0158003b270584c181730000602000842e0560000c0406001340ac00010582a33148158000303068220d02b00006020300048056
  | 6, 0, 7 => 0xc04160c044b2c000200c041600861800040180800110bb0000606000cc1a0560000c2c580c0b00ac000180800330b8158000301018ae0802b00006020303c420560000c04260a0e00ac002b0080c00088158000203068223602b0006a020b154300560000c04010c0e00ac00018084c18089518000301018102702b000060203000a6056
  | 6, 0, 8 => 0xc0406040b80ac00019784c180881580003010181e3302b00006022e818561160000c0406001000ac00018082c010d81580004018080c00173000041613060225c60000c0c08088340ac00018080c002d8158000301020221702b00c26020302022057000100606000441ac000200c041613051800030b01c0c1802b00006020b16830056
  | 6, 0, 9 => 0x406040446c0560000c0406001400ac00020080c00088d980003030004e0d02b00006020318022056000082c261408c0ac000200c04060784580003010004e1702b000060203000be056
  | 7, 0, 0 => 0x1006020b060226670000c04160c14c520570000c046503060220570000c0416130685c057000100616130604e0d70000c04260c19070057000082c180885c6c0570000c043c030604e0570000c04161318c4e0570000c2c26001401a0570000c0416310604e0570000c2c26158841a05700144041603060226170001006020b098362e7000084c1b088e06c0570000c04160008452057
  | 7, 0, 1 => 0xc0416131bc5c0570000c041613060dc0570000c78260c0441a6d70000c04160a844520570001006020b1b0222970000c041600898300570000c0416131ac5c0570001006020b098562770001006020b1a830117000084c69088e06c05700144060203000220570000c2c26000841a0570184c041613054220580001006020b098305070000c0416340605c0570000c04163386066057
  | 7, 0, 2 => 0x1006020b098002770000cee260c0441a057018082c260306048058000082c263b0446c0570015804160c044520570000c2c263a8441a0570000c0416131d0220570000c2c260c14c1a0570000c0416398985c0570000c2c11290a41a0570000c261603060223a7000082c260c1c86c0570000c04620c084700570000c041613044e2057000580c18088346c057000084c70088e06c057
  | 7, 0, 3 => 0x14406020b098101170000c0477130ac220570000c0416130acf80570001006020b19c301170000c041603060f60570000c3011148e01a057000082c260c0906c0570000c0416130aca60570000c4c06000441a0570000c047a13060f20570000c2c260a8441a057000100616131b0220d7000082c06158446c0570000c0416131e04e057000084c18138e06c0571d8d404160306022058
  | 7, 0, 4 => 0xc2c2d0c0441a0570000c04161309d060570000c2c34130601a057000082c260c1346c05700010060241018301170000c041617148520570000c041613000a60570000c0416031c022057000082c060c0b86c057000082c06000446c0570000c042b088a4700570000c041640860668070000c0416131fc480570000c04160c1f8520570000c04160d89c52057000082c26089f46c057
  | 7, 0, 5 => 0xc0426030005c0570000c048803060660570000c04161a098560570000c0416130545c057000082c18108a46c0570001004161306c223670000c2c260c1f81a0570000c2c260d89c1a0570000c04160c21c520570000c2c860c0441a0570000c2c260c2141a0570000c0477130605c0570000c0416131d45c057000082c840c0446c0570000c0416130204e0570000c04162289830057
  | 7, 0, 6 => 0x158041613000220570000c0416130acfc0570000c04161f818300570000c0416430ac220570000c041613061160570000c2c26171481a057000082c260d0446c0570000c041603060400570000d141603060220570000c04161306ca00570001006020b098306470001006020b09912117000584c18280346c0570000c4c2b088e01a0570000c0416168ac220570000c0418170a470057
  | 7, 0, 7 => 0xc0416130ad0e0570000c04060c084700570000c0416430605c057000100416131c0223670000c0416030a0220570000c0416158cc520570000c0416130611e0570000c4c18170e01a0570000c0416168605c0570000c4c00088e01a057000584c18108346c057002382c8d0c0441a0570000c04260c230700570001006020b018304070000c041603084a40570000c2c18198a41a057
  | 7, 0, 8 => 0xc04160c09ccc0570000c0416000cc520570000c0416131a4420570000c04162a818300570000d2491130ac22057000100416130604e3670000c043c0c0442e05700010060213060223870000c04260c240700570000c0426158b87005700010060244018301170000006020300066056000082c73130446c0570000c04161315c10057000082c26158846c057002380416468ac22057
  | 7, 0, 9 => 0xc041603060820570000c78060c0441a0570000c2c26318441a0570000d2491130605c0570000c046513254220570000d280203000220570001006020b0ac222970000878260c0446c6d70000c2c620c0441a0570000c04160c16c520570000c041613061260570000c0426000b870057002380416468605c0570000c0416350604e0570000c2c26158cc1a0570001006160c044520d7
  | 7, 0, 10 => 0xc043c030ac220570000c041603060840570000c04160c045340570000c0499130ac220570000c0416310ac2205700008ee260c0446c0570000c2c264c0441a0570000c0416030612e0570014404260c044706170000c2c26000cc1a057000082c260c14c6c0570000008030101800116000082c11290a46c0570000c046513044a40570000c04260c258700570000c04160306058057
  | 7, 0, 11 => 0x584c11290346c0570000c0406000b8220570000c0416130613e0570000c041624898300570001006024f01830117000100616130ac220d70001006020b0605c2970000c04620c0cc700570000c0416338604e057000083011148e06c057000084c06000446c0570001006020b000222970000c041613274220570000c049c0c04470057000100416131b0223670000c049b0306022057
  | 7, 0, 12 => 0xc0416030454c0570000c041603060860570000c041603294220570000c041600818300570000c0416130a0420570000c043c030605c05700290041613054220570000c043c030002205700000060203020220560000d461613288220570000c04260c045426d70000c0416310605c0570000c04a040860220570000c04160c100520570000c0416130acb60570000c261613044a43a7
  | 7, 0, 13 => 0xc0416130614e0570001006023106022387000084c2b088e06c0570000c04160c17c520570001006020b018302170000c04160404452057000082c860c0446c0570000c0416132605c0570000c26260c044703a70184c04161302022058000100616130605c0d70000c2c263c0441a0570009830111c0346c057000082c2d0c0446c05700010061613000220d7000082c34130606c057
  | 7, 0, 14 => 0xc0406000440a3a70000c041613061580570000c2c26040441a0570000c2c2608a0c1a0570000c0416032ac22057000082c18198a46c057002a904260c0441a0570000c044c03000220570000c0416408604e807000082c260c045520570000c043c1306822057000082c26171486c0570000c044e0b098302e70000c2c1b088a41a0570001006020b099501170001006020b09830907
  | 7, 0, 15 => 0xc041622818300570000c0416030cca40570001006020b098309670000c0416030615e0570000c2c34030601a0570000c041613080a40570184c04161306c5c0580024922260c0446c057002a80482130ac220570000c2c060c0441a0570000c041657060420570000c04263804470057000084c18170e06c0570001006020b098002e7000084c00088e06c0570000d5a16180ac22057
  | 7, 1, 0 => 0xc04060c0cc700570000c2c18138a41a0570000c04160c045600570000c041609060220570000c04260c080700570000d14260c044700570000c04161a018560570001006020b098805270023806020b1cc220570000d5a16180605c0570000c04162e898561170000c0416030ac220570000c04160d8b852057000584c18198346c0570000c0416130acbe0570000c0488030604e057
  | 7, 1, 1 => 0xc0416131a466057000082c620c0446c0570000c04161589c520570000c0416030605c0570000c2c260d8b81a0570000c04160c140520570000c0416132c8560570000d6216130605c05700010060213060803870000c042610948700570000c041613044fa0570000c0416130205c0570000c0416130b906057000082c26158cc6c0570001004160c04452367002a80482130605c057
  | 7, 1, 2 => 0xc2c6a0c0441a0570000c04160009c520570000c2c260c0456c057000082c260d8b8460570001006020b0981e1170000c0416132d4220570000c2c18089981a0570000c0416132d0220570000c04161306166057000102c260c0441a3670000c04160306c420570000c042614044700570001006020b01822527000000602030004e0560000878060c0446c057000082c26318446c057
  | 7, 1, 3 => 0xc041613180220570001006020b098d21170000c0416350ac220570000c0416130aca00570000c0416130b0a40570000c041613104a40570000c04260c045740570000c041615844cc05700238060203000220570000c2c265c8441a057000100416130ac223670000c2c261589c1a0570000c041613061700570023806023b8602205700010060203060223870000c04265b84470057
  | 7, 1, 4 => 0xc2c670c0441a0570000c04160c0b8cc0570000c2cbc0c0441a0570000c04260c25c700570000c0416132ec220570023806020b0d0300570001006020b098e01170000c04260c0b0700570000c04260c10470057000100416130605c3670000c04160306046057000082c263c0446c05700010041613000223670000c2c260009c1a0570000c0406000441a0570000c04060c04542057
  | 7, 1, 5 => 0xd04060c0441a0570001006020b018303370000c041624818300570001006020b098302070000c04160c190520570000c0416338ac220570000c04160c2fc52057002b42c300c0446c0570000c0416130617c057000082c1b088a46c0570000c04651306c220570000c0416130a0660570000c04620c09c700570000c0416350605c0570000c0416130457a0570000c041613000a0057
  | 7, 1, 6 => 0xc2c26448441a0570000c0416338605c0570000c041613060a60570001006020b099841170000c26161306c223a70000c0482030ac22057000ed82160306022057000082c060c0446c057000584c1b088346c0570000c042608a98700570000c04260c10c700570000c042652844700570000c041613061800570001006020b09842527000082c26040446c057000082c2608a0c6c057
  | 7, 1, 7 => 0x82c26628ac22057000584c70088346c0570000c042655844700570000c04a013060420570000c041613310220570000c0482030605c057000082c18138a46c0570000c0416130acc80570000c049b61860220570000c04165706066057000082c060c1f86c0570000c2c810c0441a8070001006021306042387000082c70088a46c0570001006020b09850117000082c34030606c057
  | 7, 1, 8 => 0xc041603061900570000c042619948700570001006020b0998e1170001006020b098302c70000c04260c2bc700570001006020b09830417000584c18138346c0570000006020b00430056000000602000442e0560000c260203000220570000c04160309ca40570000c4c18088e01a0570000c0416132245c0570000d10060c0441a057000082c260d8b86c0570000c0416030618c057
  | 7, 1, 9 => 0xc04160306c660570000c04161306c400570000c04810300022057000082c261589c6c0571d80c261603060220581a80c04162606022058000082c6a0c0446c0570000c04060c09c70057000082c26628605c057000082c260c1406c0570000c042615844700570001006020b09830977000082c18089986c0570000c04160c045920570001006020b2b8301170000c0488030ac22057
  | 7, 1, 10 => 0xc0416130619e0570000c04260c0b8700570000c0416130619c0570000c041613334220570000c041603044fa0570000c0488030605c057000000606000441a0560000c0416131a44e057003300416130ac220570001006020b09836407000082c260c04596617000082c26380b86c0570000c2c2b088a41a0570000006020b098280560000c041603060480570000c04161332822057
  | 7, 1, 11 => 0xc2c300c045aa0570000c04160c0842e057000082c670c0446c0570000c2c18170a41a0570000c2c00088a41a0570000c041613061a80570000c0416030609a0570000c04a013060c80570000c041613045a60570000c04260d884700570001006020b09822a670001006020b0983043700010060213044a43870000c04160c045a40570000c04160c045a20570000c04d00306022057
  | 7, 1, 12 => 0xc04161306c820570000c043c03060220570000c041613045b20570000c2c060c0841a0570000c04166c060220570184c0416130005c0580000c0434030002205700009ae16130605c057000000602030005c0560000c042634884700570001006020b060222970000c04160c240520570000c0416158b8520570000c2c060c1401a0570000c041613061ac0570001006020b01836117
  | 7, 1, 13 => 0xc04621584470057000082c810c0446c8070000c04a06d860220570000c04160c258520570001006020b098665270000c0416030ac420570000c0416130a04e0570000c041613045b40570000c043c1a0183005700010061613060220d70000c2c26540441a0570000c2c26158b81a0570000cc418088e01a0570000c0416000b8520570000c04260c08c700570000c04161306c58057
  | 7, 1, 14 => 0xc04620c0b8700570000910060c0446c05700380041613060460570000c041603000420570000c04df0c044520570000dbc0203000220570000c04650c0445205700010060213060663870000c041613084fa0570000c04166e8ac220570000c2c26000b81a0570001006020b01830277000082c261b8446c0570014404160c04452617000082c266e0446c0570000c0416130ad20057
  | 7, 1, 15 => 0xc041671860220570000c26160c044523a70000c04167106022057000583011148346c0570000c0416570604e0570000c041603060a60570001006020b098362170000c0416130ad2c0570000d240203000220570000c04a013060660570000006020303c220560000c041613045c2057000ed82260c04470057001442c260c0441a6170000c0416132a05c057000084c18088e06c057
  | 7, 2, 0 => 0xc041616860be05700010060250098301170000c0426139487005700158041603060220570000c04260c318700570000c04160c045cc0570001006020b09844117000000406000446c0560000c2c06089481a057000082c2b088a46c0570000c041603054220570001006020b018d81170000c041613061ca0570000c04161306842057000084c183f0e06c0570001006020b39030117
  | 7, 2, 1 => 0x2a8060203000220570000c041613061d2057000ec04161306c660570000c04260c320700570000c04163804452057000082c8d0c045d00570000c041613090a40570000c043c3386022057000584c2b088346c057000082c18170a46c0570000c0c18088e01a0570001006020b09830237000082c00088a46c0570000c046513000220570000c041613061ce0570000c2c26078441a057
  | 7, 2, 2 => 0xd14160c044520570000c041613061d60570000c2c26380441a0570000c261613000223a70000c041613134a40570001006020b099d4117000584c18170346c057000584c00088346c0570000c04160c0cc2e0570000c0416030b8a40570000c04260c090700570000c04260d8cc700570000c2c26348441a0570000c040615844700570000c041603060fc0570000c04160306c4e057
  | 7, 2, 3 => 0xc2c26281481a05700010041613060223670000c0426348cc70057000082c26158b86c05700008c418088e06c0570001006020b060802970000c04060c0b8700570000c04161094852057000082c060c0846c0570000c04161303c5c0570000c0416030610e0570000c043c13060426d70000c04160c045d80570000c0426089f4700570000c041642044a40570000c04160c08052057
  | 7, 2, 4 => 0xc0416131a45c0570000c0418108a4700570000c2c260c3c41a0570001006021306c223870000c042603000420570000c2c060c0cc1a0570000c041614044520570000c2c260c0801a0570001006020b098d82170000c2c260c3c01a0570000c041677bb8220570000c047713060420570000c04840c044700570000c041613045da0570001076c10b098301170000c04260c13470057
  | 7, 2, 5 => 0xc043c0b098501170000c2c26140441a057000082c260c3d46c0570000c2c26610441a0570000c04260c045e80570000c0416030ac660570000c0416130ac400570000c0416131c05c05700010061613060800d70000c04167989822057000082c26000b86c0570000c2c26109481a0570001006020b0602217700010041613060fc367000082c260c3c86c0570000c4c18280e01a057
  | 7, 2, 6 => 0x10061603060220d70000c0416133e02205700008ca260c0446c0570000c041603000660570000c041613061ee0570000c041613000400570001006020b0984e5270000c041643060420570000c2c26360441a0570000c2c260c3d81a0570000c0416130ccfa0570000c2c47130605c0570001006020b09830c670000c4c18108e01a0570000c04161686042057000100602131a422387
  | 7, 2, 7 => 0x1006020b098363370001006020b018561170000d5a0203000220570000c04267e04470057000100602130604e3870000c041603060b60570000c0416133ec22057001580416133e8220570000c04167c8ac220570001006020b098004070000c04160c25c520570001006020b09830c870000c04160c0b0520570000c04160c104520570000c042615884700570014404161306046057
  | 7, 2, 8 => 0xc04a0130604e0570000c2cae0c0441a0570001006020b098227d70000d22260c045fe0570000c041613068660570004c2c260c0446c3a70000c2c26638441a0570000c04161314ca40570000c042600084700570000c0416130a05c057000082c06089486c0570000c2c260c3f81a0570001006020b098302470000c0416133085c0570000c2cfd0c0441a0570000c049b0c04452057
  | 7, 2, 9 => 0xc04260c14c700570000c041608a98520570000c04160c10c520570000c0416130ac580570000d36260c0441a0570000c0416130ac820570000c041652844520570001006020b018302e7000080c18088e06c0570001006020b01800117000082c260c4086c0570000c2c260c1101a0570000c04060c046020570000c042680044700570000c041903060220570000c2c260c25c1a057
  | 7, 2, 10 => 0xc4c11290e01a0570000c2c26528441a0570000c041613000580570000c0416130008205700010061613060a00d70180a081616860220580000c0416818605c0570000c04260a844700570001006020b06042297000100602131b02238700158041613044a4057000082c26348446c0570000c041603060800570000c0416130ad2e057000ec9c1613060220570000c0416570ac22057
  | 7, 2, 11 => 0xc0416130ac860570000c2c060d8441a05700010061613060420d70000c04db03000220570000c041603060be0570000c041655844520570000c043c03060420570000c04161318c420570000c041603020220570015804260c044700570000c0416570605c0570000c0416130ae0a0570000c041631060420570000c2c2608a981a0570001006020b098341170000c04161331c5c057
  | 7, 2, 12 => 0xc04160c09c2e0570000c041619948520570001006020b1cc4c1170000c04160c2bc520570000c040615868220570001006020b09856217000082c260c3c46c0570000c04260c1f870057000082c060c0cc6c0570000c04260d89c70057000082c260c0806c0570000c0416130620e0570000c043c13060666d7000082c26830446c0570000c2c18088a41a057018082c260306040058
  | 7, 2, 13 => 0x1006020b098002170000c04263489c700570000c04260c21c70057000082c26140446c0570000006021a018000560000c0418198a4700570000c042603000660570001006020b098d83370000c041633860b60570000c0416130b94c0570000c042617148700570000e10023b898220570000c047713060660570000c0416158445205700010041613060803670000c04161306c48057
  | 7, 2, 14 => 0x10041603060223670000c2c060c09c1a057000082c260c4286c0570000c041613060640570000c2c26158441a0570000c04160c0b8520570000c04164206c22057000082c2615854660570000c04161306c9a0570000c2c26199481a0570000c04160306c5c0570000c2c260c2bc1a0570000c261613060580570000c0416131e0420570000c04168486022057000084c18108e06c057
  | 7, 2, 15 => 0x1006020b0982a11700000060203088220560000c0416030ac4e0570000c041643060660570001006023b898301170000c041603060a00570000c2c260d9401a0570001006020b098ea1170000c050c03000220570000c4c18198e01a0570000c041616860660570001006020b098305370000c04160d884520570001006020b044a42970000c041613062160570014406020b09830247
  | 7, 3, 0 => 0xc0416130621c057000082cae0c0446c0570000c2c260d8841a0570000c04161309cfa05700010061613044a40d7000082c260c0b06c057000082c260c1046c0570000c2c260c4341a0570000c043c03044a40570000c04162c0605c0570000c0426158cc700570000c2c260c0b81a0570000c041613020420570001006020c0445238700010060213018001170000c04161308506057
  | 7, 3, 1 => 0xc042603020220570001006020b218301170000c041689844520570000c0416720ac220570000c04260c046240570000c041613046220570000c0416880608c0570000c04160c08c520570001006260c044700d70001006020b0b4301170000c0416130621e0570000c0426000cc700570001006020b0d04c1870184c041613060460580000c0416030004e0570000c2ce40c0441a057
  | 7, 3, 2 => 0xc041613460220570001006020b0985c5270000c0416130684e057000084c11290e06c0570000d40260c0441a0570000c04161304490057000100602130ac223870000c04161345c220570000c0516130ac220570000c26020b098302070000c04260c16c700570000c2c26110441a0570000c0416134545c0570001006020b098307e70001006020b098362770000c05140c04470057
  | 7, 3, 3 => 0xc04160c084cc0570000c04161306ca60570000c0416130ac46057000100602130605c38700010060213000223870000c05190c04470057000ec06020300022057000082c060d8446c0570000c04a0130ac220570001004161306042367000111c020b234301170001006020b098308770000c0416720605c0570001006020b060662970000c0416570618c0570000c2c260c08c1a057
  | 7, 3, 4 => 0x4161306c4605600010061613060660d70000c041613046380570000c04260c100700570000c2c26750441a0570000c04168d8ac220570000c0416130885c0570000c043c03060660570000c04161318c660570000c0416350604205700010069248898301170000c04160c046348070000c041603060c8057000ed82160c044520570000c04163106066057000082c18088a46c057
  | 7, 3, 5 => 0xc04260c17c70057000082c06380446c0570000c042604044700570000c042691044700570001006020b098563370015804161306c220570000c04161348422057000584c18088346c05700144041613054220570000c041613062400570000c0416130623e057000082c183f0a46c0570000c04168f060220570000c04a0130605c057000082c26558446c0570000c0416130463a057
  | 7, 3, 6 => 0xc041613948520570000c0416130605e0570000c041613062480570001006021e018301170000c2c180885c1a057000082c060c09c6c057000584c183f0346c057000ed8216130ac220570001006020b18830117000082c26158446c0570000c043c130604e6d70000c041633860420570000c04160c318520570000e461613060580570000c4c1b088e01a0570000c261616860223a7
  | 7, 3, 7 => 0xc0426030004e0570000c4c69088e01a0570001006020b098305b70001006020b098d82770184c04161306c660580000c0416158442e057000082c26159f86c0570000c04160c320520570000c2c260c0464c3a70000c0477130604e0570001006020b099301170000c0416131e066057000084c18198e06c0570000904260c0464a0570001006020b098003370000c0416133a85c057
  | 7, 3, 8 => 0xc041613140a40570000c0416089f4520570001006020300022057000082ce40c0446c0570000c0416130ad8c0570000c04260d8b8700570000c043c570602205700010041613044a43670000c2c26139481a0570000c04160c090520570000c04160d8cc52057000082c260c4346c057000ed8216130605c0570000c04659386022057000082c260c0b86c0570000c0418138a470057
  | 7, 3, 9 => 0xc0416430604e0570000c2c260c0901a0570000c0416130ad900570000c04160c134520570000c2c260d8cc1a0570000c041603060640570000c041640860428070000c2c06158441a0570001004260c044703670000c4c18138e01a0570000c0416168604e0570000c04160c0b82e0570000c04161302066057000d4060203000220570184c0416030605c0580000c0416130cd06057
  | 7, 3, 10 => 0xc0528130602205700011540241098301170000c2c060c0b81a0570000c048803060420570000c2c06000441a0570000c2c18280a41a0570000c0416130ac480570000940260c0446c0570001006ad0b0c030117000d406020b0d0300570001006020b06c222970000c2c26089f41a0570000c04261589c7005700000060203068220560000c0426348b8700570000c04260c14070057
  | 7, 3, 11 => 0x41613054660560000c04bc0c044700570000c041613000480570001006020b018301170000c2c18108a41a0570001006161306c220d70000c041603061200570000c0416030ac5c0570000c043c0303c220570001006020b098305f71d80c261613000220580000c045d03060220570000c043c0306c220570000c04260009c700570001006020b098101170001006020b09822837
  | 7, 3, 12 => 0xc053113068220570000c04161306260057000082c26978446c057003042c260c0465c0570000c04160c0cccc0570000c2c26159401a0570000c0416130625a0570000c041696060220570000c041615884520570000c041613062560570000c0416130b8fa05700010041613060663670000c2c260d0441a0570000c041613062540570001006020b0d00c1870000c04161304652057
  | 7, 3, 13 => 0xc0416030612c0570000c041642000220570000c0416130009a0570001006020b0604e2970000c0416350606605700000060203000420560000c0416030005c057
  | 8, 0, 0 => 0xc26020b098301102c0000004018082c260c085c00020b09830111c0d80b000018082c060c0440a3a80000e10020b018301102c00006020b1300c180881600000018082c2608a980ae000000c042608948700570000006020b0994a1102b80006ad010584c18170160000301059b618088a40b00001ab404161300022058000ec06020b098302702c00154020b09830111b01600003010584c1808cc80b0000000c049b1306022057
  | 8, 0, 1 => 0xa6c1613060223602c0000003010584cab08815c00030105902260c0440b000018082c2615844fa0580000c04166d898561102c00006020b4d44c181381600003014302c269a0600b000018082c260c0cc52058002a806020b09830c602c0000803010584c1b0881600000018082c18088a40ae000184c041616860220580000c2c260c0441b3302c000a203010584c181981600000018082c060d8440ae0001859b6260c0441a058
  | 8, 0, 2 => 0x6020b098561102b80006020b09830117401600000018082c26199480ae000214406020b098301180000c041613060225302c0000003010584c1857815c000301059b6260c0b80b0002880c041613061200580000c04166d898001102c00006028605830111481600003010f02c260c0840b0000000c2c260c0441a0570000e6e020b098301102c0000602134d030111c01600003010584c1808c980b0004700c04161806022058
  | 8, 0, 3 => 0x6020b098310d02b8000694010584c112901600000018082c260c0b80ae0001c2004161306042058002b4041613060223602c00006021e0980c180881600138018084c18088e00b00001c302c260c0441a0580001006020b098302702c00000030109830331c015c00030b09830110681501000018082c2615868220580000c04c113060223802c0000003010580c1813815c00034900878260c0440b0000200c04161306022298
  | 8, 0, 4 => 0xc041603060223602c0015403010f04c180881600003010584c2e089480b0000180a1816130605c0580000c050c0b098001102c0027203010584c1808816000000200c04260c04470e00018082c060c0441a0580000d280213060223802c000000301059c81808815c0003840082c269a0440b0000000c04161306c42057000000803010584c1129380006020b0d04c180881600003014302c26158440b0004700c04160306022058
  | 8, 0, 5 => 0x15806020b098301102c00076030b098301106816000020b36c4c18088d80b0000180878260c044700580000c0416132ac301102c0000803010584d340c04600000018082c260c08c0ae002880c04161306c220580000dbc020b098301102c0000602130605c111c0160000401ce8041613060230000000c04a013060220570000c050c0b390301102c00006021e0584c11290160003b018082c18088a40b00001a480416131d422058
  | 8, 0, 6 => 0xe100213060223802c000003b608584c1808815c0000010584c18088d80ae00018082cef130ac220580023806020b098302102c0000938018082c260c04600003010584c1129014750000001006020b09830337000ec06020b098561102c00006023d0584c181701600004018098216130602300001cf0041613060220580000e46020b098301102c0000692010584c180881600003010584c2b0a8440b000018082c269d86022058
  | 8, 0, 7 => 0x1006020b09a7c1808c00006021e0584c181981600000018082c180885c0ae000200d28020b098301180000c26020b018301102c00000020b098307e1b015c0003010584c18138a40b0000185a6a260c0441a0580000c26020b098305f02c0000602860584cea0881600000018084c1b088e00ae000200c053d0b09830118000ec06020b098302e02c0007603010584c000881600051018082c260c09c0b000018084c18088e00a3a8
  | 8, 0, 8 => 0x61603060220d02b8000803010584c181704600000018082c26139480ae0001d04041613060220580000c05400b098301102c000000301098d2111c015c00020b09830111b4fc0b000018082c8103060220580001006020b060222902c00006a3010584c2b0881600003010584c1808b540b000018082d35130ac220580000a181613060223602c00006020b09830118d016000aa018082c260c0440b000010584c18088d80a808
  | 8, 0, 9 => 0xc044e0b098301102c0028603010584c18088160008e018082c26089480b0000000c041613060480570000c04161306022cb02c0028403010584c180881600000018082c260d8cc0ae000000c0416030ac22057000ec06130b098301102c00000030109830271c015c00e0018082c260c0b80b0000200c043c0b0983011800010061613060220d02c0000708010584c1819816000030105a6a260c0b80b0004700c041613060c8058
  | 8, 0, 10 => 0x6020b210301102b80006020b098301197016000030105868060c0440b0000200c04161300022058000100708010584c1808c0ec06020b0980c180881640000018082c260c1340ae00018082d1013060220580000006020b018302e02b8000003010580c0008815c008e018084c18088e00b000018082cbc13060220580000d24020b098305b02c00006020b09822520681600003010580c1808814c30000000c041613044fa057
  | 8, 0, 11 => 0xc041613060234602c00006ad010584c1808816000030b098301106d140b0000000c041613068220570000c0416a2098301102c00006020b2044c181081600003014c42c26158440b000018084c18088e06c05800000061613060a00d02b8011c0301059b6180881600000018082c18108a40ae000001006020b09836117000ec041613060223602c000060213060223806816000034a0082c260d8440b0000184c04161306042058
  | 8, 0, 12 => 0x803010584c1813b800000301058e62608815c0051018082c18088a40b0000105a6a260c0446c0580000006020b098562102b80006021e0584c0f088160008e018082c260c0cc0b000018082c5d13060220580000c043c0b098361102c00006de010580c180881600148018082c260c0440b0000000c2c260c0841a0570000c04880b098302102c0028e03010584c180881600003840082c260c2580b000018082c260d8b822058
  | 8, 0, 13 => 0x14406020b098561102c000000301058225214815c0000010580c18088d80ae000223806020b098301180000c04161306c22051d4000061613060222906816000000180878260c044dae000184c041613044a40580000c0416030ac301102c000a2030b09830110681600003568082c810c0440b0030980a081613060220590000006020b098002102b8007603010584c1864016000030105a92260c0440b00001a4804160306022058
  | 8, 0, 14 => 0x6020c044523802b8000003010980c0008815c0000018082c260a8440ae000001006020b098d81170000c04650b098301102c0029403010584c180881600003010590226089480b0000200c041613060220d80000c0416130ac222902c00006130109830111c0160000001808ee260c0440ae00018087816130604e05800010041613060223602c00006020b09830113e816000030109830111c4040b0000000c041613060a6057
  | 8, 0, 15 => 0xc04169a060222902c000041613060223602d3600003840082c260c09c0b0000000c4c18088e01a0570000006020b0b4301102b80000030105868260c015c0003a60082c260c0440b000018082c260c0b85205800000ac020b098301102b80006024089830111c01600051018082c260c0b80b0000000c2c26089481a0570014406020b098001102c0015403010580c180881600004018082c260c0446d000a580c04161306022058
  | 8, 1, 0 => 0xc0416130ac302102c00006020b0980c181081600003490082c670c0440b0000180982160c044520580000006020b0985c5202b8000613010584c181981600003a88082c260c0440b000018584c1808836a00580000c04160c0445205a7c00000030109856111c015c014e018082c060c0440b0000000c041613060fc0570000006020b098362702b8000692010584c181081600000018082c860c0440ae00018082c260c045fe058
  | 8, 1, 1 => 0x69248898301102b80006020b09a682b08816000030105902260c0cc0b000018082c260c0840a6d8000000602130605c3802b80008030105904260c04600000018084c00088e00ae00000082c260c0846c0570023806020b098361102c00270030105830111481600152018082c260c0440b00000238041646860220570000c04260c044700530c000000301058303314815c0003010584c18170b00b000018584d340c0441a058
  | 8, 1, 2 => 0x4e006020b098561102c002a803010584c180881600000018082c26158cc0ae000001006020b060222970000c047a0b098301102c00006020b09a68181701600003013042c26158440b00001a5004160c04452058002a806020b098302102c0000803098082c260c0460000301058301114d4c0b0009c00c2c260c0441a0580023806020b4d4301102c00000030b098303306815c0003012202c260c0cc0b000018082c260d8441a058
  | 8, 1, 3 => 0x8030b098301106b8000803012202c260c04600000018082c26000cc0ae00018082c1817044520580000c041613060423802c0000602608584c181701600003490082c26089480b0000000c043c03060220570000006020b098c61102b802aa03010584c18088160008e018082c260c09c0b000010584c18088a46c0580000006020b188301102b80008030105902260c04600003568082c060c0440b000288082c260c0446c058
  | 8, 1, 4 => 0xd28020b098302e02c0000694010584c000881600003010985618088e00b000018584c18170441a05800000041613044a43602b80006029b0584c1810816000000200c0416130ac22e00018082cef13060220580000d240213060223802c00006020b09aae180881600003010f02c18088a40b00001a500416130ac22058004e006020b098302e02c0007603010584c180881600004018082c911306023000018082c260c046ac058
  | 8, 1, 5 => 0x1006020b2784c1808c001c003010584c180881600003010583011148147500001809361613060220580000c043c0b098561102c00006020b36c0c180881600003098082c260d8440b00001a8c04161306022058002a806020b098225202c000070801058301114816000000200c0416130605ce000000c0416131e0220570000004260c044703602b80006020b098562e08816000000200c04161300022e00018f02c260c0441a058
  | 8, 1, 6 => 0xc043c0b098302e02c00006021e0584c000881600000018082c26040440ae0001c202c260c0441a0580023806020b0998e1102c0000003010584c1141815c0004018082c261806023000002a8048213060220570000c041640898361102c0000692010584c181981600003568082c260c0840b0005500c04260c044700580000c0416130005c1102c0000758010584c18088160000001ab42c300c0440ae000000c04160d84452057
  | 8, 1, 7 => 0x6020b0604e2902b8000803490082c260c04600003098082c260c09c0b000018084c18088e00b5a80000c041613060660536c0029c030109830111c01600003ac8082c260c0440b000000082c260c0cc6c057000d406020b098301102c00006020b09830119281600000018082c34030600ae0001c200416130ac220580000c0416130ac303302c00006020b0980c181981600000018082c060c0440ae000000c2c260d8441a057
  | 8, 1, 8 => 0x8020b09830111b38000602988584c180881600000018584c18138340ae00018091016130604e05800250041613060223602c0000803010584c2b0c04600004018082c2603060230000000c04161306c5c0570056c06020b098301102c0015403010584c1819816000030105902260c09c0b000018082c26000440a3a80000c0416130605c2302c0000602860580c180881600003840082c260c0b80b0001d80c04161326022058
  | 8, 1, 9 => 0xd5a0213060223802c00006020b06022291b016000045500c041613060230004700c2c260c0441a058000082c260c0b8223602c00006020b09830331c016000020b09830111b5780b0000000c0416130ac4e0570000c04160c044520d02c00006ad010584c112901600000018082c6a0c0440ae00018584c18088340b5d80000006020b098305002b800000301058301133015c015c018082c260c0440b0004700c04160c04452058
  | 8, 1, 10 => 0x23806020b098001102c000094e018082c260c04600003490082c260d8440b000018082c260c0840a8080001006020b09830111c400006020b0985611068160003b018082c060c0440b000018082c260c3c4220580000c2c260c0441a3602c000000301058ce1808815c0000018082cbc0c0440ae000180a6c1613060660580023806020b098561102c000075f010584c180881600000018082c260009c0ae00010f02c260c0446c058
  | 8, 1, 11 => 0xc0416130605c3602c0014803010584c2b0881600003568082c260c0cc0b000000082c260d8446c0570001006029b0584c1808c00006020b098302e068160000301059b626089480b000018082c26000441a0580000c050c0b36c4c1802c00006020b098301150816000020b09830111b01475000840082c260c0446c0580014406020b098301102c0000003012080c1808815c0003010584c2b088d80b0004700c0416130605c058
  | 8, 1, 12 => 0xc041640860222902c00006020b2084c2b088160000401ab404161306023000018082c26158604e05800000060244018301102b80006020b0980c181381600000010584c70088d80ae004700c04a013060220580000c2c8213060220d02c0000760010584c1808816000aa018082c260d8440b0000184c04160c044520580000d24020b098302702c000000301059021808a01c0004018082c26468602300001809b6260c04470058
  | 8, 1, 13 => 0x6020b0ac222902b800061640898301106816000030105904260c0b80b000018084c18088e2c40580000c0416130ad441102c0000613010584c2b0881600035018082c060c0440b0000200c041603060220580000006160c044520d02b8000602860584c112901600003010584c1813814db0001d80c041613060420580000c261613060220d02c00000020b09830271b015c0003b08082c260c0440b0000000c04260c04470057
  | 8, 1, 14 => 0x6020b0605c2902b8000602440584c2b08816000020b09830111b5900b00001d8c041613060220580000006020b000222902b80006020b4d44c18108160000301058301114814c30000184c0416130605c058000082c260c0441a3602c0000613010584c000881600003010590226158440b00001a202c260c0441a05800000000301018001102b0015403010584c18138160008e010584c18088d80b0000180a18260c04470058
  | 8, 1, 15 => 0xc041648898302e02c00006ad010584c1b0881600000018584c18170340ae00018082c26b3860220580000c04880b098302e02c00000030b098001106815c00030b098301106814c3000018082c18088a6cc0580000c041640898302e02c00006020b2044c000881600004018082cdb13060230005500c041613308220580000c0416130604e3802c002ca03010584c180881600003010592226158440b0000000c2c26158441a057
  | 8, 2, 0 => 0xc0416130621a1102c00006920105830111481600000018082c26000b80ae005500c041657060220580000d14020b098301102c00076030109830111c01600004018082c260c0840b0000001006020b098301170000006020b098562e02b80000030118830111c015c0000018082c060c0840ae001d80c041613044a40580000c0416130605c5302c00006029b0584c181381600003013402c260c0440b000018082c260c0cc0a808
  | 8, 2, 1 => 0x82c8113060223602c00006020b09860181701600000010583011148d80ae000000c046513060220570000c043c0b218301102c00006920b0983011068160000301059b6260d8440b000018082c2b0c044520580004c041613060223602c002d003010584c180881600000288082c260c044c2e0001ab40416130604e0580000c043c0b098301102c000a203010580c180881600003010584c30158440b0000200c050c0b09830118
  | 8, 2, 2 => 0xd24020b098001102c00006020b0980c2b0881600004018082c26089480b000018584c18088340a6d80000006130b09830111d380004164889830111b016000aa018082c18088a40b000000584c18088346c05700009101613060223602c0000003010580c1129015c0003010584c4c0c0440b000018584c2b0c0441a0580000c2c2603060220d02c0007603010584c181981600003490082c26158440b000018082c269d8ac22058
  | 8, 2, 3 => 0xc050c0b098361102c00007080105a6a260881600003010584c2b0c0b80b000a700c04160c044520580000c04169a898303302c0000769010584c180881600003010584c060c0b80b0000000c0416131a422057000107603010584c1808c00154030b09830110681600004018084c18088e00b000000082c26158446c0570000e46020b098302e02c00000030101830111c015c0003490082c260c0b80b000018082c269d8605c058
  | 8, 2, 4 => 0x68a0b098301102b8015403010584c1817016000aa018082c26000440b00001809821603060220580000c0416130addc1102c0029c030b098301106816000030b09830111c0340b000018082c260c084520580000c056a0b098301102c00006020b01a68180881600000018082c26380440ae005500c0416130ac22058000000416130605c3602b800a203010584c181081600000010584c00088d80ae00018082c841306022058
  | 8, 2, 5 => 0x23806020b098301102c00006020b098302702a02000039b0584c18088340b00001ab404161306086058000000803010584c182038000003010584c2129015c0003010584c18171e40b0000200c04161306066058004e006020b018301102c0029c03010584c2b08816000020b0986018088d80b0000200c04169a898301180000c0416130ac223802c0000003010584c1878815c0000018082c060c0cc0ae000000c04161306040057
  | 8, 2, 6 => 0xc041613234561102c0007603010584c1b08816000000200c04160306022e00490082c260c0446c0580000d28020b018301102c00006ad0105830111481600003b68082c260c0440b000018584c8d0c0441a0580053806020b098302e02c000a203010584c890881600003014d82c26158440b0000000c04260c084700570000c0416130605c3802c0000003010584c2808815c016c018082c260c0440b000b580c04161306022058
  | 8, 2, 7 => 0x82c260c0446c0536c000a2030109830111c01600000018082c260c0b00ae000000c041613060820570000c041688098302e02c00006020b018302e08816000a4018082c260c0440b0004700c041640860220580000c0416130605c4602c0000416130ac30111b01600003568584c18088340b00001db804161306022058000082c2603060223602c0007651010584c180881600003014d82c260c0b80b0002880c041613044a4058
  | 8, 2, 8 => 0x1808781603060220580000006020b098309702b80006ad010584c2b0881600000018082cae0c0440ae00018082c26468605c058
  | 9, 0, 0 => 0x82c260c0446c057018082c261586022058018082c26030602205801a4804161306022058018082c2618060220580000c0416130605c0570000c04161300022057018082c260c0440a6180000c0416130ac22057018082c9113060220580000c2c260c0441a0570180910161306022058018082c8113060220580000c04160c044520570184c04161306022058018082c821306022058
  | 9, 0, 1 => 0xc041613060420570200c041613060220580000c04160306022057018082d3513060220581d80c041613060220580180a18161306022058018082c260c0440a8080000c04161306022057018082cdb130602205801ab404161306022058018082c2646860220580180a6c161306022058a700c04161306022058018082c260c044700585500c04161306022058018082c260c0440a6d8
  | 9, 0, 2 => 0xc0416130604e0570000c04161306c22057018082c260c0440a3a801c20041613060220580180878161306022058018082c260c0b8220580001006020b0983011701a50041613060220589c00c041613060220580000c041613060660570180982161306022058018082c269a060220580000c04260c044700570000c041613044a4057018082c260c044520582880c04161306022058
  | 9, 0, 3 => 0x18082c260c0446c058018082c260c0441a0584700c04161306022058
  | 10, 0, 0 => 0xc04161306022057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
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
  | 0, 0 => 0x38e739b000000000000000fc000000000003ff3fffffffc0000000000000000000000000001ffffffffffffffffffff00000000ffffffffffc000000000000000007fff0000001ffffffc000000000000007fce6e60000001ff9f800000000000000007e00000fc3
  | 0, 1 => 0xfc0fc0f000000000003f000007e1fe07e07800000000001ff39cdbf0ffffffffc0007ffffff0000001ffffffffffe000000000071ce736000fc00000000000000003fe739b7e1ffffffff80000000001ff39cdbf0ffe38e3300000000000ff9ce6df87fffffffe00000000007e00000fc3
  | 0, 2 => 0xfffffffffffe07fffffffffff801fff800007800ffe0001ffc0003ffc0000000038e000f8f80000000001f800000000000000007fce736fc3fffffffffffe0000003ffffff800000000000000fc000000000003ff38e38e33000071ce6e6e39ce6dc65f800000000000000007fce736fc3
  | 0, 3 => 0xfff0000000000000003fe739b7e1800000000000e39cdcc0000000003fffffffffff8031919ffffffe006000000000003fe73730000000ffc000000000e38003e3e00000000007ff8000000000000001f800003f0c00000003c007ff00000000000001f81f81e01c70007c7c7e0f838fc3
  | 0, 4 => 0x38e739b0000007ff8007e0fc1fe00003ff03ff00000000038e000f8f80000000001fffffffe000000000071ce736000000000000001c739b980000000007e07e0000700001f001f83e003f0c71c71ccffff8e319191c6319239bfffffffe00038e73730000000000
  | 0, 5 => 0xfff000001c0398038e739b7187fffffff8000e39cdcdc739cdb8c8003ffc003f00000000001ff8000000000000000000000071ce736000ffffffff0e38003e3e3f07c1c7e18007fffff800ffe0000003fffc003ffc003ffc0f81f00ffffe007e007fffffffe1c70007c7c0000000000
  | 0, 6 => 0xfff0000000000000003ff80007ffffffffff80000000001fffffffffc00000003ffffffffff0000001ff9c71c71980003fe737371ce736ffe000000000001c739b980000000000e38e399ffff006323238c6324007fffffffc380000f800fc1f001f86000000001f80000000000ffc0000
  | 0, 7 => 0x38e739b0007ff8007f87e0fc1fe01ffc00fc00c000000000007e000000000001ff9ffffffffe003ff80007ff0000fff00000000fffffffffffffffff80000000000000000000000000000000000000000007ffffff0000001ffe001ffffe1ffc007fff800ffff000
  | 0, 8 => 0xfc000000038e7ffb0000007ff800000e01cc000039c038c0000000000007e00000e39ce6dff8000000000003ffffff8000000000000e38000001c0398038e739b718000000000000e000001c739cdb8c000000003fff80000001c631920000000000000038e737371ce736e32
  | 0, 9 => 0xfff000001ff39b980000007fe7fffffffffff000000000000000038e38e33000071ce6e6e39ce6dc65fffffffe0003f000000000000ffcfff000ff0fc007c03fc007fe0001ffffffffffff00000000000003ffffffffffc0007fce6e6e39ce6dffc00000001ffffffffff81fffff03c
  | 0, 10 => 0xffffffff0001c739b9bfe739b7f9800000007fffffffffe0000000000000000000007fce6e60000000001ffe000001ffc007fff800ffff00000000000fffe38c6464718c648e681f81f87f8e3ffe0e0e07c1f1c0f3ffffffffffffffffff0000000001fffffffe0003fffffff1ce736fff
  | 0, 11 => 0xe38e38cc000000000038e739b0000007fffff800001ffffffc0000003ffffffffc007ff000000000000000000000000000000007fffffffffe38000000001c7000038e739b71900071c000000ff9cdcc0039c03ff0003ffc03c0f81f00ffffe007e006001ffe001f83807300000ffc0e30
  | 0, 12 => 0xfc1f800000007fe07fe7ff80000780003e0001ffc000000fffc00003c007ff0000ffe0001ffe001c700000038e7373000e700e30ffffc0f00e38003e3e3f07c1c7e18007ffff87fffc1fffe003ffffff00000000000000000000000000001f800000000000000007e00000fc3
  | 0, 13 => 0xfc0fc0f00e38003e3e38070187017fff1c7f8000e39cdcdfff9cff8cfffc0000000000000000000000000000000001c70007c7c7e0f838fc3fc0fc0f000000038383f070187e18007e0000700fc1f000003e003ff3f03ffffc3ff800fffffc1fffff86001ffe001f83fe7ff3000ffc0ffc
  | 0, 14 => 0xfc0000000001f800003f000007fffe07e078071c001f1f1ffffffff0ff000000038e0000000fc1f071f87f81f81e01c70007c7c7ffffffffffc0fc0f00ff8003e3e3f07ffc7e1ffff1c660000e39cdcdfff9cdbffc00000003c71fff070703e0f8e001fffffffe1c70007c7c7fffffffff
  | 0, 15 => 0xffffffff0e38003e3e3fe7f9f7e1ffffffff8000e39cdcdfffffffffc00000003c71fff070703e0f8e079c71c719800038e7373700e030e02000000000001c739b980000007187ffffffff800fffcdcdfff9cdbfffffc0000000071c0000e380001c65f81fffe01c70007c7c7e0f838fc3
  | 1, 0 => 0xe00e00c00001c739b9b8070187010007ff800000fc000000000003ff3fff8e3300007ffe6e6e39ce6dffe001ffe001f83f07f80000ffc0ffc03f00000f001ffc00000f800001e000000007800ffe00000000000003fffffffc3f07e0ff00001ff81ff8001ffe0000000000000000000000
  | 1, 1 => 0xfffe38c6467fffffffff8007ff807fffffffffe003ff03ff0000000003f07e0ff000000000001c71ffffe00038e737371ce736e32000fff000001c739b98000000000000000007fff0000001ffffffc003f03f03c038e000f8f80000000001fffffe01ff83ffff807ffffc0fff
  | 1, 2 => 0xfffe38c6464000000000700700600000001c1c1c739cdb80bf00000000000000000fc00001f87c71c7199ffff8e73737ffffffe321c01c030fffe0006060718c648e0fff800007fffffe0001fffffffffc00000003c000000000ffe0000001c71c719800038e73730000000000
  | 1, 3 => 0x1c700fffe38c6464000c600e6000000007800ffe0001ffc0003ffc003ffc0038e000f8f8001f001f80001ffffe1f83f07f80000ffc0ffcfff00000f001ffc0003ff80007fffff8007ff81f0000001ffc00fc003ffc000000007e00000fc00001ffe000000001c70007c7c7e0f838000
  | 1, 4 => 0x1c700000fffe38c64647180000e68000000078e3ffe0e0e0000000003f03f03c038e000f8f8fc1f071f87fffffffffffffffffffe0f838fc3fffffffffffe003e3e3fffffffe180000000071c0000001f83e0e0000000000003ff800ffff001fffe00000000001e003ff80000000000ffc
  | 1, 5 => 0xe38e38cc0001c739b9b8e739b7190000000007e0fc1fe000000003ff0003ffc03ffffe0ff00fffffffff800038e67fffc718c8c8e318c91cdfc0fc0f00e38003e3e3f07c1c7e1fff800007ffffffffffffc0003ffffffffffc0000000000ffffffffffc01c01801c70007c7c700e030e02
  | 1, 6 => 0xfc0fffff0e38003e3e3f07c1c7e1ffffffff8000ffffffe0000003ffc0000000038e000f8f80000000001f81ffffe1c70007c7c7e0fffffc3fff000000001c739b980000000007fff1c660000e39cdcdff39cdbfcc00000003c000000000fffce6c001ffe001ffe07c0f807ffff003f003
  | 1, 7 => 0xfffe38ff0001c739b9b8e739b7197fff1c7f8000e3fcdffc739cdb8cc0fc00003c71fff000003e0f8e078001ffe001f83f07f80000ffc0ffcfff000000e38003e3e3f000007e18007ffff87ff001fffe003fffc003fffffffc38e000f8f8fc1f071f86001ffe00000000000071ce736000
  | 1, 8 => 0xfc0000e38003e3e0007c007e071c000000000e39cdcdc7000038c80000000038e71cfefe0000000001ffe000001c700000007e0f838fc3000000000001f8000000000007fe7e000000071c001f1f1f800003f0c00000003fff800000000000000000000000000038e737371ce736000
  | 1, 9 => 0xfffffffffffe38c646400000000071c71c660000fffffffc739cdbffff03ffffc38e000fffffc1f071f8600000001fffc007c7c00000000000000000000000000003ffffffffffe07e07807ff001fffff83fffff0fffc00333c0001f00e6ffe006c0060000000000038e737371ce736000
  | 1, 10 => 0xf001fff9b98000000000000000007fff1c6323238c6324003ffc003fc00001f00ff0000000007c71ffffe00038e7ffff1ce736e32fffffffff001ffc00000f800001e7ff80000781f03e0001ffc00fc00fffc003ffc0001f0000ffe0000007ffffffffff83ffff807ffffc0fff
  | 1, 11 => 0xfff000fff001ffc0003ff80007ff800000007ffffc00001fffffffff0003ffc003f0000f800001ff81f81f81fffe01c70007c7c7e0fff8fffe38fffcc0fc1ff3ff9b8e7ffb7ff01f81f87f8e3ffe0e0e07c1f1c0f00fc0fc3fc007ff000003e0000078001ffffe1f83f07f80000ffffffc
  | 1, 12 => 0xfff000000001c739b9b8e00007197ff80000781f03e01ffffc000000ff03f03c0000000e0e0e39ce6dc04001c70000003f07300000e700ffc000fff000ffff83fffc007fffffe0007ffff87e0fc1fffe003ff03ff00fc0e033c007ff060603e0e0c079fffffffffffffffffff1ce736e32
  | 1, 13 => 0xffffffff0ff9f83ffe3f07ffc7ff8007ff800700001f000003e003f000fc00003c71fff070703e0000079ffe001ffe07c0f807ffff003f003000fff000001c739b980073807187e0700600000001c1c1f8380c3f0c71c000cffff8e319191c6319239bffe001fe00000000007ff003f003
  | 1, 14 => 0xfffffffffffe0000000718c6480071c7ffe60000ff9ffcdc739cdbff8000000000000000000ffffffe000001ffe001ffc007fff800ffc0000ffffffff0ff8003e3e3f07ffc7e1f1c71c660000e39cdcdfffffff8cb8e3fff3000071ce6e6e39ce6dc65fffffffe00038e737371ce736e32
  | 1, 15 => 0xfffff0000003fffc00000000071c71c660000fffffffc739cdb8c8003ffc003f07ffffff001ff81ff9f81f81e01ffc007ffffe0f838fc3fffe38cc00000038383f070187e180000000071c001f1f00000000000003ffc003807e0f800001f001ff9ffff81fe1c70007c7c7fff83ffc3
  | 2, 0 => 0xfff00000000000000038e739b0007fffffff871c001f1f1f83e0e3f0f8e38e330000000e0e0e39ce6dc0400000001fffc0000000000000000000fff000001f8398000073807fe71c7ffe60000e39cdcdc73ffdbff8000000003ff800ffff0000000000000000001ffc007fff8000000000
  | 2, 1 => 0xfff000000001c7000038e739b7190e38e399ffff1c632320000000003fff8e33000071ce6e6e39ce6dc65fffc7199e003fff3737ffe736fffffffffff0001c739b9b8e739b7ffffffffff8000e39cdcdc739cdb8c8000000000007e000000000001ff9f81f81e1fffc007c7c7fffffffc3
  | 2, 2 => 0xffffffff0e38003e3e3f07c1c7fffff8000078000000001ffc0003f0ff03f03c038e000f8f8ff9fe7df86001ffe001ffff07fff800ffc0ffcffffc0ff0e38003e3e3f07c1c7e18007ffff87ff001fffe003fffc00000000003c71fff0707fffffffffffffffffe1f83fe7ff371cfff6ffe
  | 2, 3 => 0x1c700fffe3806400718c648e60007ff8007e0ffffffe003ff03ffc0fc0fc3fc71fff07070000000001ffffffffe38fff83838000000000000fff000ff9f83ffe0007fe07fe00000000781f03e01ffffc00fc00c003ffc003fffe0ff00001ffffff9f81f8fe61ffc007cfcfe0f8f9fc3
  | 2, 4 => 0x1f8000000000007fe000000000000ffffffe0000003ffc003ffffc0000000000001fffe00000000001ffffffffff8e318c9fffffffffffffffc739b9bfffffff197e07e07807ff001f1f1f83fffff0c0000000038e000f8f8fc1f070001c71c719800038e73737fffffffff
  | 2, 5 => 0xffffc0f00e38003e3e3fffc1c7ffffffffff800000000000000003ffc71c71ccffff80000001c63192000001ffe661ffff07f8c800ffc9ffc1c700000fffe38c0000718c648e6f1c7ffff8000e39cdcdc73ffff8c80000fc03c71fff07070000f80079ffe001ffe003ff80007ff003ffff
  | 2, 6 => 0xffffc0f0fffffffe3e3fffffffffffffe0787f1cffff1f1fffe0e3ffff03fffc03fe7e0fff8fc1fff1fffff1ff1f81c738e7f7f7fcff3eff3000000000001ffffffc00000000001f81f878000ffe0e0e00000000f3fffffffff8e7fff8f8ffff071fffc7fc7f9e0003fff3f3f1ce736e3e
  | 2, 7 => 0x3ffffff8000000000007e0fc1fe00003ff03ff000000003fff8000000ffffffe001fffc7199fffffff3737fffffffffffffffff0e39c73fbfbfe7f9f7f9800000007fffffffffe000000000000000003ffffffffffffe0000001f81f81e1fffffffffffe0f838fc3
  | 2, 8 => 0xfffffffffffffffffffff80007ff8e380019f81f006003238c0024004003ffc000007e0ff000000001ff9ff1ffff81ff3fe7fff7fcfffefffffffc0f0ffffffffffffffc1c7ffffffff807fffffffffffffff03ffc00000003ffffff0000ffffffe001fffff1f9fc73ffff7f7ffff3efff
  | 2, 9 => 0xfff000ff0000000000000000000071c71c667ffffffffffc739cdb8cbfffffffc0000000000000000000000000001fffff07f807ffffff000fc0fc0f0ffffffffffffffffffe1f1c71c667fffffffffffffffff8cbffffffffc000000000ffe0000001ffffffffffffffffff800ffc0ffc
  | 2, 10 => 0xffffffff0fc00000000007fe00000000e39987ff00032320006324003fff8e333fffffffffffffce6dfffc71fff99fffffffffff1cfff6ffe00000000f03e0000003ff801f8007ff800007fffffffffe0000000003f03fffc3ffffe0fff8ffffffffffffe000000003ff80000000000fff
  | 2, 11 => 0xffffff00ffffffffc03fffffffff8007ff8000000000000003ff03ff3fffffffc0000000000000000000000000001ffffffffff800ffc0000fff00000ffffffffffffffffffff8007ffff800000000000000000003ffc00003fff8000000ffffffe001c71fff99fffffe7ff37ffffffffe
  | 2, 12 => 0xffffffff0fc1f83fc0000000000000000000781f03e01fe0000000003ffffffffffffffffffffffffe001ffe0000000000000007ff0000fffff8ff8fcffffc73fbfbffffffff98000000007ff0000000003fffc003ffffffffffffe0ff00fffffffff9ffe00001ffffff80007ff0000fff
  | 2, 13 => 0x7ff807fff0000001ffffffc003ffffffffffffff0000fffffffffe001ffe01ffffffffff8000000000000fff00fffffffffffffffffffe7fffffe67fe0fffffcdfffffdbffc003ffc03ffffe0ff00001ff81ff9f81fffe1fffffffffffe0fff8fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49249255dfee921090bdfffff92a124924802240fc05000494a503ff3fffffffe2494929595925295b25000000000edb5b6b53536d6b526d7924924aaffffffffffd242109241a492492affff4908485ffffffc9529a69a6215b2ffceee665ad6a5ffdf804800048209294147e02800fc3
  | 0, 1 => 0xfc0fc0f02c30496e2e3f05c147e1fe87e87a1f3d65bf5f5ff3fcfbf4edb6db6a80005b7bdbd0000001b57ffffffffbfdf6d6bebfbfffffb7cfd26d255bf7ecb5a9abff7fdffe9ffffffffdfbff7fffffffbfefffeffe39e330d96f3deeeeff9de6dfe7ffffffff5a6adbdedeff2bcadfeb
  | 0, 2 => 0xdb6db6ffbb7e07f5fff6d6b5f801fff924807a48ffe5051ffca503ffe492492aabcf5b7fdfd4808020907fa0ca0886cb596b5357fcef36fd3ffffffffffffb6b5f5fffffffdbe36db6daae6d2fc050016def7b7ff38e38e330492f1ce6e6e39ce6dc65fa0ca088edb5b6b5357fdef76fd7
  | 0, 3 => 0xfff65944b65befda9abff779b7fdc92492555fbff7ffffe921084920d659659dea4d00311199a5295a0036db6db55bfdfff7ffbb2d6b52ffe900900a02e38497e3e1202008241fff924805208b6e5051fc8a003fae492492abf6d7ffbdbd4900000907f81f81e05c7092fc7c7e0f838fc3
  | 0, 4 => 0x41041044124a821090b8e739b108124fff8027e0fc1fe00497ff03ff2492492aafdffbfffff4908424907ffffffff36df4d6bebf9ef7bfb38924924aa9b6fe7bdfdd0421092017e07e000170824bf051f83e003f0c71c71ccfb6d0e319191c6319239bffffffff36dfcf7bfbe9ad6bfd2a
  | 0, 5 => 0x6dbfff559b6fe23dd0bcf7bdff9c7fffffffcdb7f3defefe7bdeffce8927ffc013f06c0d70024bff816f8924924ab36dd04212179ef7bf210ffffffffaf3d6dff7f7f97e5eff5c922492afa48ffe505092252b520f6d8003fec0f81f00ffdb4007e007ffffffff5e7adbfefeed2d4bddab
  | 0, 6 => 0xfdb249002410494a0a3fb94a07ffb6db6daa800000000016def7b6df2db6db6abffffffffff6dad6a5fffcf3cf398ad97fe777373def76ffe82082088124bc739b990421092010c30c319d49a00622323084224007fffffffebcd5b7fdbdfe5f95bfd6000924009f81202100125ffc0254
  | 0, 7 => 0x4104104456ca921090b9ef7bb12a2494922aa7e0fc1fe0124908b5202db4924039247f728286ca5281ffffffffffffb6bffdedefffbdedfffdb6db6fffffffffffffffffffb6ba492492ac492000000124a52b4001249249562491252828925295a906001b6dfe16dc006beb800d6bf000
  | 0, 8 => 0x49249255dfee921090bdfffff92a124fff8005a0f01ee00413de03ce1965965115b2fe86a42e7bdeedff9249249542497dfffffa084212483618e3844124bc23990b8e739b71830c30c220925e10c485c739cdb8c020820847b6d04000001c6319208800000000249586313130c6312612
  | 0, 9 => 0xa69fff885fcbff3ff9996ffe97ff7fffffffffffdb5afafb6b5afe4a3aebaeb766dbf1ce6e6f3def7fc65ffffffff9b4bf95ecadb7bdedffc924492aa4fc095d0af492ffe012b924924807fff4908484921084a4a3ffffffff7fbffefff7f7fffffffc00000000a59524212100d4352014
  | 0, 10 => 0xffffffffbf7feffffffff7fdfffdedb6db7ffffffffffffb6b5afd20e082082215b2ffceee64108424905ffe4920104964921214924212928000000006490184202030842006281f81f87e8e3db40e0e07c1f1c0f3ffffffffffffffffffdb5ad7fb57efbefbdc2497dffffff1ce736fbb
  | 0, 11 => 0xe38e38cc124b8631b1b8e739b518249492557a484912b2bffca500953fffffffff6d7ffbdbddb5295bb5724924955124a494aca9252940254e3861844124bc71898b8e739b719534f3cc42b65ff9ddcccb7bd4bff8927ffc00e46c8d956a4912925256493ffe009f83e07b80125ffc0f7c
  | 0, 12 => 0x2496db004fc1f81a80092ffe07fe6db00000580803e0051b68000000fffdb6d57f6d7ff2828fff7bdbfff451c711024978e737330ce712e32ffffc9f0ae396dfe3e3f97c1c7f5924fffffa7f7fc1ffae497ffffff2492492aa24949295950000000001fa4da4ab5a689294147f2bcadfc3
  | 0, 13 => 0xfc0fc0f02e38497e3e3e0781c7c1f5d71c6e8925e39cdcde7b9cff8cbffc9240200049200009240001250000000004c3092b43436068106c3fc0fc0f02e38497e3e3f07c1c7e1924fe4802740fc1f000497e503ff3f03fdbfcbdf925fffffc1fd7ff876dbfff55bfdfff7ffbb2dffd2ffe
  | 0, 14 => 0xfc9249006491f94a0a3f294a07fffe97e97a971c24bf1f1fdff7f7f5ff01b0140b8e1256868fc1f071f87f81f81e05c7092fc7c7e5f978fd7fc0fd2f06ff8d97ebe3f2fffc7ebf7df3ce60925e39cdcdeffbddbdf80d80d83f471eda070703e0f8e029fb7fb7ea5c7092fc7c7f7fdfdfff
  | 0, 15 => 0xffffffffbf7feffffffff7fdfffdf7df7dee8925e39cdcdeffffffdf800000001430a48020201a0684029c71c719824978e7373718e636e22a28a2888124bc739b998631897197ffffffffffffffffffffffffffffffc9240240079e2020f3c4201e75f93fffe05e72d2fefc7e0fcb8feb
  | 1, 0 => 0xe20e20c8124bc739b9b847119701124fff8026c0fc17a00496f703ff3df79e730492fbfeeeee39ce6df76db7ffeab9fcbf07f805b7ffedffc03f00900d081b6800000f80a001e492000007a48ffe5050920000120fffffffff3f97f2ff95b6fffdbff8493ffe001202404a800009480928
  | 1, 1 => 0x64901842020b294a016adb6fffd57fffffffffedb7ff4bffc002490013f07e0ff000008400901c71f7dfe36df8e7bfbf1cf7bfe32a69fff881b4be73df99046b496956db6db7fffffdb5afafffffffc953f03f03c0b8e125f8f8d81a071b07fffffe01ffa3ffff947ffffc0fff
  | 1, 2 => 0x10410422edb438c6464200000040f08708620925619c5c5c739cdb84bf01b0140b0c1252828fc17051f87d75d75bbffffae73737ffffffe761c21c231edb41846060718c648e2fffb6daaffffffed4d5fffffffffd24800003d242480000ffe52804a9c71c719824978e7373618c636c22
  | 1, 3 => 0x1451c722edb438c6464308c600e6800000003a486da5050db4a501b5edb7ffeaabcf5b7fdfd6c1f921fd6493ffffe9fcbf07fca925ffedffcfffb6daafdb5ffef6f7ff94a07ffedb0007fd81f03401afb6800fc003ffc924039247f72828fee5281fffb01b01e05c7092fc7c7e0f8386c3
  | 1, 4 => 0x1c714522edb438c64647184200e68120120568e3db40e0e0200808003f93f93eabcf5b7fdfdfc1f071f87ffffffffffffffffffffafebffebffffffffffffffffffffffffffffa492492ad79e0008081fcbf2f490000000000092800424200084240016da49201e923ff941436d2940fff
  | 1, 5 => 0xf3cf3cee9b6fe7bdfdf8e739b719124db68027e0fc1fe00495ad03ff1b6fffd57ffffe8ff42fffffffff800030c66db68308c8c86118c90c5fd2fd2f5af3c497e3e3f97e5efe1fffdb6d57ffffffffffffdad4bffc92492400000000000024a52816f9e01e01c05c7092fc7c740e030e83
  | 1, 6 => 0xfc0ff6ff2f3c497f7f7f07e5efe192492480000024a505000000036af64b64bd6bcf125f8f8da5a97a907f81fa5ea5c7092fc7c7e0fcbdfc3fffa6988924be7b9b9b4d21096957fff3ce65b2df7fddddffbbcdbfed24924957fffa484242ffffffe4a8924000aa60340680356da003f003
  | 1, 7 => 0xfbee38ff926fc7b9bdfcf739ff1979e71c770925e3fcdffc739cdb8cc0fc06c17471eda020203e0f8e0796dbfff559fcbf97fca925ffc0ffcfffb6daaaf3d6dff7f7f934087f58002492a812500084840035afc003fb7fb7e8b8e5b7fdfdfc1f071fd6cb3ffe883697446ba171cf7b6b38
  | 1, 8 => 0xb40fc0a02e38497e3e1b07c087e1f1c514440925e39cdcdc718c4b8ca492492aafdffbfffff4908424907ffedb6ab5e7adbb4347f2fcbdfeb249b6d004d81f82f4009294a07fe7e05a050171c24bf1f1f81a043f0c00000003fffa4842424908424001b6db6dff36dfcf7bfbf9ef7bf612
  | 1, 9 => 0xffffffffedb53ce7676694a56cd4f1c71c660925e7bddddc739cdbacff03f93e8b8e125fdfdfc1f071f8724924955ffffffffffa48421248300000000000000000009294a012a7e07e078173d24bf5f5f83e8ebf0f6d800332c0681f00eedb4006c0078618619824978e737371ce736612
  | 1, 10 => 0x924924aaffffffffffd2421092418c30c319f6da1c6323238c6324316490002a800001700bd0000000007c71e79dc24978e7bfbf1ce736e32ffffffffd9a5b6a56564fcaf6c9e6db0002ad81f03e00d5b6800fc00f6d8003fec0d01f00bddb4005a007ffffffffffebffffdefffffedfff
  | 1, 11 => 0xfff249fff4b5ffca2f7ff94b6fffb6db6daafffffd0d485fffffffff0927ffc013f07e0ff0024bff81ff9f93fb7e05c7092fc7c7e5fdf8fffe79fffcc5fcbff3ff9b9efffb7ff016816852861db40e0e0340d080f00fc0fc3f4616da050503e0b8a078493ffeaa9f83f07f80125ffedffc
  | 1, 12 => 0xfffb6daa9b6fe7bdfdfcf318979d6db00055581f03e01ffb68004800ff4bf4bd66dbb0cf2f2f3def7fe24493cf2008d83f07700125ef40ffc249fff004fcbf83fd0892ffe97fe124fffd527e0fc1ff2a497ff03ff00fc0e433430eda060603e0e8c079fffffffffffffffffffdef7bffbb
  | 1, 13 => 0xffffffffeffdfdffff7fbfffefff924fff800780b41fa00483f203fa00fc0b42b471eda070703e06840792480015460340f807fa480012003b6dfffaa9b6fe7bdfdd867bc979d7e072060130c24bd1d1f83a0c3f0c618000cf92d06308191c6109218a924000aa0000000000492002d000
  | 1, 14 => 0xffffffffedb534a565679ce76cb673cfbee60925f79ffcdc739cdbee924924954492a084242f7ffffe4a8001b6d5416dc006beb800d692000ffffffffeffdfdffff7fbfffeffff5d75d6e8925e39cdcdeffffff9db9e7fff306d2f9cf7e6e39ef6de75efbefbdc2497cf7bfbf1ce736f3a
  | 1, 15 => 0x924aa0000002565400000000079e79e770925f7fffffc739cdbacedb7ffea93f07f7ffbd24bff81ffff81fc9f45efc92fffffe0fa3afc3fffe79cca6196dfb3b3f9761a7f5ec06c078171c24bf1f1b0340e120c927ffc013e07e0fd0024bfb81ff9fa5f81ea5c7092fc7c7f2f83dfc3
  | 2, 0 => 0xfff65944924ba69090bcf739b59c7edfedfa971c24bf1f1fcbf2f7faf8e38e330492f1ce6e6e39ce6dc6524924955ffff6d6beba484212000249fff004fc1f83fc0092ffe07fe73cf7de60925e39cdcdcf7ffdbdf8002492a82db800d7d70008424001201249545efc92ffffa404212483
  | 2, 1 => 0xfff6db559b6fe79898bcf7bdff9d0e38e399f6da1c632323084224627fff9e732492f9ee6e6f3dce6de75fffcf399edb7fff7777ffef76fffe79e79cc124bc739b9b8e739b79d77df7dee8925e39cdcde7bdeffceadb6db6ab3697f2bd9524a5281ff9fa5fa5ebfffdb6fd7d7fffffffd7
  | 2, 2 => 0xfc9fc9f02e38497e3e3f07c1c7f5fff924807a48ffe5051ffca503ffff4bf4bd6fdfb2dfafaffdff7ffa6493fff549fdff07feb925ffd2ffcff6fc0ffae3c4dfe3f7f97c1efe1800492550125001afae001084800000000001430a48020225a56844a9ffffffffbfdfff7ffbfbfffffffe
  | 2, 3 => 0xc31c711edb43806400718c648e6124fff8027e0fcbfe50497ff03ffc0fc0fc3f471eda07070340d0e051ffffffffb3cf6d4bcbc9a96af928b6dfffaaeffdfdffff5b2ffe87ff80000000180d01a00d4920004800c927ffd553fbfe0ff4224bffffff9f81f8de65e7892fcfcfe0f8b9fc3
  | 2, 4 => 0x2496db004d81f80a00092dee07fe00000000000024a5050000000120c001249540000000000001295a00000000000c920b2941406108404c7fffffffffffff7bdfdffffffffbf7e07e97a97bf24bf5f5f83fafff0f6db6dbfebcf5b7fdfdfe5f97ad87c71c719824978e737373def76e76
  | 2, 5 => 0xfdbfc9f02e38497e3e3fbfcbc7ff924924800000000000000000024a071c71ccfb6d0c211111c63192298493ffe669fcbf07f88925ffc9ffc1c70c311edb438c2020718c648e6f1c75d6e8925e39cdcdc73deff8c80b40fc2b471eda070701a0f84079ffe492abe923ff94147ff296dfff
  | 2, 6 => 0xffffdbf5fffffffebebfffffffffffffe4f87f5cffff1f1fffe5e3ffff27fffc1bfe7e5fff8fcbfff1fffff1ff1f87cf79eff7f7fcff3eff3924924aa00016def6f40000002418168168500009240a0a00000000a3fffffffffef7fffdfdffffbfbfffc7bc7b9c2497cf73f3f1ce736e3a
  | 2, 7 => 0x4924925500000000002dbdef692a0000000023606c0d400495ad01b5000000001db6a4842426dad6a44a9fffdf7bbfffffff7777fffffffffffffffffbf7feffffffff7fdfffd800000003b6d6dad4d4921084920f6da492abffffffffffffed6a4daffc9fc9f5fffffffffffe8fa3afc3
  | 2, 8 => 0xffffffffffffffffffffffffffff8c300019d01a00600323080024004926db4000005a0bd000000001b51ff3ffff8fff7feffff7fdfffefffffffedfaffffffffffffffdbd7ffffffffd57fffffffffffffff4bfff6d924957ffffff6a6affffffedaffffff3f9fdf7ffff7f7ffff7efff
  | 2, 9 => 0xdb6000ff8024048025649001680079e79e777ffffffffffd739cdbacdb6db6d540000000000925295b250925b6cabfffff47fa17ffffff6d4ff6ff6ffffffffffffffffffffebfdf7df7fffffffffffffffffffbdffffffffff6d6da9595fff7bdb6f9ffffffffffffffffffffffffffff
  | 2, 10 => 0xffffffffcfe5b4b5e56dbfff6dbe0000c319849200022220004224003fffdf7bbfffffffffffffdeedfffefbfffddfffffffffff7dfff6fff49200055b03e020010b6d001f8007ffdb6d57ffffffffffb69084b6aff6ffffd7ffffedfffaffffffffff6da492000002db94140000000dab
  | 2, 11 => 0xffffff55ffffffffdabfffffffff924b6d8000000000000496f702df2db6db6a800049295950000001251249b6d55ffffffffffb6dffd26d7ffffffffffffffffffffffffffff8006db7f84920012b2a00252b4003ffdb6d57fffeda4242fffffff6f9df7fffbbfffffe7ff37ffffffffe
  | 2, 12 => 0xffffffffcfe5fcbfe56496b56ed449200055581f03e01fe920004800ffffffffffffffffffffffffffffedb64920000000000005b72940b7cffaffafdffffdf7fbfbffffffffb8002492a85b700084840035afc003fffffffffffffaffd7fffffffff9ffe49201ffffffb5357ff6b52fff
  | 2, 13 => 0x36dfffaaffffd91ae85ffffffedf3ffffffffffffffffffffffffffff6dbfff55ffffffffffa48d692dabffffffffffffffffffffffffffffffffffe67fedfffffddfffffdbffc927ffc03ffffe8ff426dbffa5ff9fdbffff5fffffffffffedfffafff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 367 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 367 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 367 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 367 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 18
  | 6 => 172
  | 7 => 1229
  | 8 => 814
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa0f72dbb66b996f964e0184154113769
  | 5, 0 => 0xfc31b8dfee5cfd40ecf467f0e32e086eddbc5bd3af4bc28dae95224c9847456297d78af374cd9a9a7438f86064b5138550ec1c114f2da98c4b6e27ba38e6b0cf1037368a0406acae
  | 6, 0 => 0x580722f057d8a9505770af83574b98ab570391cf561da92553dfd2e253c40fc65379454553360c85531cd7355158b7eb5018b2de4d70c40d4ab531fb4a09453849c1e48f482ef31446661236464f5a4b43c694e4435242793f83c2793c1df2e83bcfcef338f6e6f7379b9937368c5a8d36718c9231fe715f30b5568d30ad12cc2e9800da2e3fe1d42e2ac7832ca9bbbb2c37b41b2bad5ebf2b50a4bf28ef72ff28a8250f251540ed24679294201312651db2516b1c5ab04c1654c8f2144f0b7f12bcd4ae10381af0101efd130b6fcb420aca6ca009fd017c09cfad7008d0c58a07dc73d9073533b607179c1a05e582a605d8c9c4023aecf80138ac99000c3944
  | 6, 1 => 0xb14772d0afabdf91af8bc245ac249b3daa01199ca9ce6c48a9834894a705bcc1a6a8b2dea5c6a6c9a54fc23ea440311ea1d30c399e02f8d49c4c29e19b1c9c839973adeb992c03d498f8044198852a2297c8b76c967649b9965dbf8695679b99944514f1934267df92e8a074920f52c69169d37790a094248caaba7e8c70764b8a7fb9ec875a721686f47ca685e076a28595e9738301bbaa8279ca7a824cfc0181d77d68805fa5b580473c0d7c6b488c7aa02e467923f449786307c676e9c33b749973ea72313fcc6f62bd7f6f0b996a6dbf22546d5cd4906b71c1ae696685f267d62e466377049162eafb875f4137d25b1dbef95b0a52045910660458c734d8
  | 6, 2 => 0xffab988bfec7a186fce1ea49fc79078dfa458fa1f87c622cf84cf3f4f7be7622f381d086f34a127af2bdcf31f2796dc7f0ff7253ecc96334ead5c886ead5704bea1f7193e84bcc00e51eafb4e13b5958e0459198dfa823a4ddc7b396dbd68303d9b9b4b1d741f93bd664c414d591f6f8d304c2ffd201c310cfd293a9cc761ce2ca2bf7dbc9bc4fc5c9a12d9cc94284afc8d13379c62adab6c3d1d22cc3c30b92bf92edb9be0793d8b5173845b419c3a3
  | 7, 0 => 0xc0f1ef80bd989630baad0170aef37990ae66ab50aa809520a91bd830a6f5a300a6e173a0a614bb00a5779500a04f8520998f6710975d7d209717e680926b81908ff05a50854b33408426d4b080ed28007f001d107c3285f0777873807689f95074f5184074862a9073101d6072f7f9a0703f3cf069a9c1e0693111506702c4b064302cb0625404d05adbcb605a3fcfc05936841056a15c8053fd1390536ccb804f27c6e04c274a204bc7839046c56c70414915903fd3d6703d4191c03b6601302f837d302dd727602d6b5970285c8da020c792f01d9bbc601c0a2e70195f83c01701e9d0149ad36012c01f6010131ed00fe0bba00e3454100ddacaa00086ca6
  | 7, 1 => 0x19c2d88119765125196005fc19542f8a193520121931313f19011df918fa9369185335d2181305c317d0b1b8175808f0174963751727759e170a4a6016d5794f1683187b164f3e28163e723d16338ce715cdc5e315bdb967158a5a4a14c20e4a14c0bcb214be8abf14a4e7c0148b7a5c13b0aa6913b004451399e5af137d159a133976fa130fd46b129c1f4f124f981e12373fbc12344f22122a507612244500120d0f3e11ec4a0911bc74d311523d8b11279cb4111c0f1710e7060f10d0e74110bf40241062d7fb0fe8f2f00fd0eae90fba4e5f0f6354fd0f544ec70eda3acc0e9bbe830e3a65150dcbec5d0d69f8b30d4eb07c0cd142340c51f0e90c2204c6
  | 7, 2 => 0x261edfee2616ccf42604191425c807b925ba81a225b8ea7e254d36b024dbb8c024d73bae24b64aa324a7126b2413e44d24122c432362218523519404231151c222ee679722776461226f8be6226d8973225356d5221de1df21fa9270214a7dcd212098c82115402d20e5525020ae554020a9d5a32095c4822086e9f0205f8c04203fc949200418631f83d1e61f545e271f13ed181efd96b61ec5cdd51eaa42ab1e89ccb61e4bb9171d2d173c1cf51ab41caf01861cadccc41c8d0fad1c71e4881c5b2ca51c4774511bcad3701bbca6341b61e0a31b4533881b37b0251acd78dd1acadce91abfa9ea1a8af6b41a523d9b19f6988819edad7f19cc541719c58f47
  | 7, 3 => 0x334720653300750432efd1de327c845f32607e9c3254bfcc3230459b31e6f3fb31ddb2e431d426d331bf4deb31554b22312a6a6f30fdb59830f8a76830e893b330cc821c30be633530ac60643065364c30166e862ff925e82fce003c2fa1bc442f9b7efb2f40f00d2f2ce4cc2e2af0ab2d964cd22d62ead42d3c4e342ce16d0d2cdd6e902cbc75032c76e7bc2c5edd722c5170532c46766c2c2992942ba205482b87e9732b4fb9e82aff62512a9d141729ffda8d29cd4a9829ada2222992d30e295b615628b5cf0b28ab0abf28a985ec2822d25f27b7cc6d27b0a806279ce962277ca5ed2730c36526c7b76426b72d6c2689abb7267858ab265d7657263fbf25
  | 7, 4 => 0x4128b858407c88214062af3140593ad83ff50f153fd7371e3f61959f3f565a033f4e59103f3526313ea0d5ee3e9e3d9f3e8956f83e0eeced3deb0ca83da1925e3d79f0be3d536e2e3cf65e7f3cc766ac3c766e513c75e47c3c3132a73bf33cf83bc32dcc3b8dcaae3b801cbc3b56b80b3b161c4539b58883399419c3397f8a9a39732b503969f3d63966a7d5395bc27f39023eba38b4604b3844e86f3798d13937235dc336e9b4de36b3e98136a54b32363db512362166ce35c8ed5935bce9133539ee0d35179ab53506e00b34f43fd534ee810e34d458c734b1ebf23449c641342ef2dd33f5fcc533f4f10c33af252d33ac98ca33a2557d335a973e3347b6d5
  | 7, 5 => 0x503cfc324fd139974f794c924f3dc68f4f24f7484f2366ae4edfaee24eb01f0b4e95a0e14e04f6154deb8f024db334394d4045134cbfb1264cafc42b4c940c4e4c39fd774bf7bf074b5a72b04b4d97c54b01ae4b4afd6da54af7ca634a80849f49dd75b74982a83a4974c0474966a7df495d7fa1494dc8ea492d7257491384b748f03d5148eba98648dad23848d1af47487e9e8f4803ee584763d5124745926947227eea470492d146d742a246a7880d465aa1c146343317460ffb6f45ca2a99455d472e45553f8844a83e89449cab7f444e344d4434ab204412fe8643ff3cc743c02be143865724427d6d00426a4032425f5adc421ddd714173eeaf412b806d
  | 7, 6 => 0x5d2738d75d2251fb5d0f08ab5c96a4085c539b3d5c34b5515c09abb45bffbba95bf685265bca7e095bc1c96e5bac8a5f5b5bdba75a659f515a55f5c85a3f1ea55a022caa5991bd9f595d75275852ae155843081a581c756d57e3f66c57b3b76857b392b15790f394577cac4657365bbb57070c4f56f9ffcb56b3e7e056875f76564a25305628aa9c55cf124055801ac5556324d555601229551bf51d54ab2a7e547a41505476faa354096d6653f4d42853e2c52953d69f4a53990b0a53877f18530f619e52ffcd5b52f9014652f635d452c8439f52bede4352bb119b5283bea75246ebc551bceae651b27c0b513ee1765127d96850d1a3e050a69b455048b8cf
  | 7, 7 => 0x6a5d6d8d69d17f0b69cebe9e68f996fa68f762776889e07368825ff8681828b06810f87c67d0742167bd28bd679e9220679d2e7c6770f194675ce0b8675cdf6966ea5593669225b2665459e06604f7c465cee4de65a07173655ad61764e7d4c5647e4f7463f9c22763e0daa3637fdd1c636865346322d02c62fb681962d50a1d62ccf2c4627501436252273e6220231a6200f11861c90b8661c4ca0961b8fef3614b527961200dca611354e86105ed1760f4fd0160ec502060e16aca60c7496560c2b5c860ad96c66024a0b25fe8db155fd8f5d75fc444005f4c0a025f2c42f95e9287d65e7eeda35e5e75555e3ef37e5e2af37d5e21f32a5d81b6995d448e25
  | 7, 8 => 0x7843119678276393775bb9297752afe976e90c5276e5e75976c9cbc8767f722f76547652763e52c07635c75675e3473375ab53c2758b4a9b758401bd7570a5497514684f73fad5ba73dba24373a2247d734e1a337340ec50731dec597265fc27725cb80171bb6861719899b9718f54167187a637717cb6c070cca952709007b3708d871c70833a4e7075e59c706079157059f8ea6fbc41e66f8996a36f61bd9c6f2750e36e7d88a06e37b2066e356e346e295eb96def1a866dd17aba6dc9ac696ce583776cd6c8606cc13a4b6caaddd26bfb4b7e6bdbbe3f6b828e3b6b7f01cc6b72a6146b71051d6b5988376b1de3326af397156aef6af06acca3e36a8e9280
  | 7, 9 => 0x852758b684f56da284f1a8d884a63bd984948c638494356b846c584a8429fe2383fff40483fc51d983e2b03383d5cc5e83af0ef9839010148386b1e28327345182f8317e82e8211482af60f1829bc4ac82649a2081c60dd481c22b928159c9f080b06233809a223980980f6f80761e00804fcc117ff077797fefb15a7fcc1aaf7fa21db87f7740317f570ff07f1ebabe7f16c98d7ee6df907e697d807e36f1407e2b6b0d7e1a41d17dae52e77da77efb7d8f9bac7d43dbcd7d0d2faf7c35fc257bf5e21c7ba30c417b5f54757b4e07a07b4d9d897b3c6fc47b2246947b205a2c7a94adbc7a7bde1f79fe75a079a807f8798b3f53796f7775790c87ae78bfda43
  | 7, 10 => 0x8f43dacb8f0439188ef38f198ee289038ec594d28e9fe9448e70a8f48e446f9c8e441ff08e1bccad8e112fb38deb1aab8de4625f8da333cb8da15e9c8d7cb7618d6196138d44168d8d38fc838d31ab898c27b2438befe1b18bd8affb8bd3b9018b313f378b02c9b08b00c48f8ac96ee18ab73a938aac553d8a8677738a6c67b389a81592898c180c897a6cf8896d434e896c9c9e894eb3d1890870db88d0d83988afa992888951478861bad6882df267881bae0988100a5d880948ff87f5ddf087e6404787b2204c87a8c8a6879cb8be8739ef87872f0a318698f625868e9052868b2fe386798d9d8676cf71861c2e0f860495ee85d5181e854358e085325e86
  | 7, 11 => 0x9fdbda659fd0e7a39f6208409f505e7f9f0120089ef1b5419ee8402f9eb28dda9eb04ee49e5494c79e40d3f99df5cf459d68ef7e9c88fd609c7cc1539c5450049c542b6c9bdba5659ba8a2929b875ffd9b69b2ca9b53d81d9b1fd6049b0e5f319afd2e339a5a1d339a53094c9a3a2cdd99d39a8b9987e4d798f4315a98dce24798d142879876011e980233ce97c0d07d97acbdb1976f10839757991a97457b0a9741ea31970a5a1796d51fb79661c83b957ad50395722faf9537d78c9430861d934059459331cd6c92c9a7e991519451913ddb9f9127c9dc9126458f911ea9a89113a2ba9064906e9059ab18903084ac8ff1716e8feaa4688fe80ac78f561c6c
  | 7, 12 => 0xad89a750ad3439d3ad3007c6acf9655dac65e7a8ac52b293ac1fcc24ac124d99ac013418ab825a3bab5b74a9ab533e02aafa63baaa1d5a1caa085ec7a9430d46a91443c6a8cdcb30a89574a1a88a8f0ba84df81ca84c7657a7bcc1fba783613da6c5ca76a6a46309a6971700a696b787a668c145a630e44ea5efbd1fa5e05e28a5d3210ea5b7b460a5b70c88a5ae07a4a596f8baa56db6dba543d05ca5131d6fa50d1fa2a4dddfcfa48e43f1a454e127a37e9414a30fcefea2ff17c2a2b7fc6fa2a2bdaba23591f7a20951b7a1f04adca1e27e3aa1d88848a189e56fa13bc272a11191f4a0d8e4b1a090027ba07761cba0349ecaa02c1f6aa000b1c99fe3b1b9
  | 7, 13 => 0xb8c6f41fb89cf869b89c9b0fb85cbcd7b8326cf4b7c8b347b777c4cfb754e947b71603e4b6fad843b6a35d6db690892eb6687e4cb6584a1db62bb33ab6149251b5f8e53db5f12616b5ece8e1b5c738d6b5c10d88b5a4d64fb5a174f8b57b861fb574d8fab565d870b5582c3eb51290e2b46086f6b44b4698b41eef73b3fc6aefb3dc40a1b398956eb358ba44b3199e44b2ab3aa7b28623cfb2754e97b1c24a7fb17be717b1714e6bb12b8a76b125e16cb0e010e0b0c05a58b0b93c27b03607c1b0040d53afd7ac95afa095e0af95b2a8af2f0684af1a5e06af18598aaefe9aeaaefc269baedc33f9ae7097a9ae576259ae42d19aadf88a58adc0bf04ada54cd5
  | 7, 14 => 0xc8c49cb4c8c44279c8975fb4c88e6ccdc871f6cbc861f688c6ba2a7fc639282cc55a2a10c544ca0dc4a1cf13c4a11116c48290e4c463f80ac45af3f8c4484cb1c43be9b6c439c78cc3e8b2adc3545502c33e8f23c3376a2fc30144a4c2ad4645c25b691bc244f79fc219e298c1ef4465c19019f2c1816788c1609695c07bc497c047c27ec03691f8c00c683dbffe1095bfa4f6ebbf96f89dbf92edb9bf7ad17dbeb18fb5be5ac951be3befbebe1065d6bda6d551bd8f8998bd816734bd7b3ee4bbc864ccbb9e36b6bb34bab4bb3418a8bb24fc34bace1b3bb9b383c1b9b1511cb9a4f6d3b99d2edcb96e7122b966b376b9375b9fb9012b50b8f1c043b8d73c9c
  | 7, 15 => 0xd747250bd7081d77d69cffafd64c5e49d633f60ad625efdbd61d082dd5f55755d5f04245d5b26c0fd5723b89d52c3a82d4a41cafd4a27a0dd4550fcad43ee6d4d42cda16d411b917d3e96be5d3e17c61d39c51fed35d9981d2b771aad28a48fcd2244e5fd1b7081dd1516c83d0e8f49cd0c9ffecd02833bacfd9e847cfd87c68cfcce651cf47edd7cf426a46cf380029cf1008b0ce4da72fce3f13f1ce3195c8ce2a00c4ce229952ce143b7dcdd1fc9ccdb430fbcd955fcccd745317cd6bcaf0cd679067cd3d5fe9ccf611f9cce12fcccca371dacc8a0a4acc57ed5fcc493475cbc0b069cba16045cb03894cca9d48a3c9bb2ccdc952a32ec9234adcc8f9ad78
  | 7, 16 => 0xe3d9d697e3d48edae3d1af63e3818e94e35afae6e323df01e2e37376e2e25028e20e9720e2079320e1db0a1ce1d7d1d1e1b23c2ee1923675e14ef3e7e123dac1e11b01c6e0cf0ae9e08e32fbe0183b01dfc005fcdfa25f33df7e4a35df6f9a27df2f56a6df0df2f6dedfcd84dedefa8ade98d7abde6cf44bde2863bfddb4559edda7b50cdd1950dedd12088cdd0386cadd008727dca588b8dc9f5b07dc8ee90edc456c35dc31a644dc2f9540dc203b73dc1e7956dbef145fdb57c61adb126aabdae8fa02dade628fda7cd10ada208f12da094ce3d9aee5d4d9245769d90dbaecd902d596d8d29febd8c02ba6d8b711f5d8034276d7c9d0fdd79fc674d7547389
  | 7, 17 => 0xee9f484bee99326fee5db8d9ee587d50ee573222ee4b3756edd4fa86edc8dd90ed970bf3ed970a8cecfb6a2aecd489f7ecc76811ec268c47ebea2dceebe9a055ebdb1f48ebcdba36ebbf6fd7eba62559eb936030eb8a2c20eb7388ebeb5b6847eb1eb0d8ead9fd4deab87239ea86bbddea267ae4ea010cc7e9e44460e9615dc4e9608915e8d49d57e8975068e7e61875e7e545a2e7e1bd1ee7d97a98e7aefbcee7ab016fe74ea068e7391618e72f4d8be72a9f36e6f6c964e6c04563e69c1567e668c321e65905a8e5fe8281e5d309aae5cf861ae52a800ee519b546e500e72fe4fd9b43e4d7559fe4cb9d88e4a125cde47c4251e44858dae3e8e48ce3dca0a4
  | 7, 18 => 0xfc792c06fc64b55cfc29c4fafbb3eaeffb70e3a1fb1d43cffacff10dfaa06856fa82cad5fa51a22ff9deadd5f9c01992f9b12052f90d54b9f90d2aacf905cab7f8b10098f8aa079bf8718d19f86e9ce7f85763bff85107b4f7c7322ff7a2b9c8f78595cbf73aca35f70633a4f6819ca5f5cfbdb3f5a8419df59009adf5466ae0f543e80cf4eb92e3f4d3bca8f4cad83af4ab13bdf4a87c20f4959a9af494a606f4668ef8f43e127df4328f65f3c280c9f3bfb546f3a53ff6f35e7998f2c921e4f2a5904bf29d48ebf22a66b7f116c312f0f93e04f0efa983f0b3b958f0af8180f0a226bdf09c7637f05a6807f01e2c64ef728f91eee682d4eee42dfdeec995dd
  | 7, 19 => 0xffd52eb8ff6babe3ff27f417fefc7330fed01455fecccd56febaaa94fe2600bafdf39789fde618fefde20363fd9c6aa0fcb365c7
  | 8, 0 => 0x11f56dd811f2fca411984aaf1134d98b1133706110fb98ac0fd78a7a0fc3b1df0f597a970f3fa5900f3808bd0f1efb710f0eb80d0e5a47ce0e0815b50dcb36fc0d82bce40c773f860c61d3620c5d09e50c0d30c80bfe0a830ab35a530a944c7d0a7c280e0a7084620a39349c0a165c0409de22d109d68ccf09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b074f5184069910f8068a02260611f02b05dedabf0542e9eb053879fc04d926380449746d03b7b6530335e21d030b9f2e029f3d0302364b0c02211b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e600274461000825aa
  | 8, 1 => 0x29c14690299e18fb298a64c92946da2728c93b4a28c7ba93281f543527b71d742788a41f26404a9025c7729b254a64ef24ebbc022417f12f2406283b23c8f7f1237cdf7523511c7e2337f35b22a83ace227957f7223364cd20e98c7920d53b2f209f6777207f55312073dbac1f6c42e51f521a9e1f233dd11f1de2f31e6c691a1dedaf2f1d6cc1251d29cf891cca14431c4f9d401bfa5e071b5837d81b3c369e1b23c1681aea0a4d1acd78dd1a8a871e19d9378519cec22119adf713194af0fa191da051179e92531795e897165c071915d5932115c9f8f41526407d143b447a13d5d67113753dcd13741cbf12dcf80212afea6012859ef0120700081203cd3d
  | 8, 2 => 0x3d79f0be3d5b38783d4653de3d421e443d156d413cecc7523cd658e83c82caf53c5a87423c1a0eb13b7a38d33ab903833a93fdb63a5d6d8d3a4adc8f39b588833958a0f3392c4c5d38e13390378e462f375cae6736b8da2f36a4a3bc367490733665029135758c3a353ad8eb3517af4534f24128346df122343d60ba340a2dc332f7a62632ebe7773281b02f3242a89b321af59831f62cad31e4c1ee31cd2cc231caa44b3157935130290db42fd2b83c2efa42272eaf12402e5ad0f42e4d59812de250752dc2dfc42dbc729b2d85324f2d616a342d5db3a82d3e919c2d0125432c1b908a2c07c3d52b745f432b6edaf12b61d0852b1fd4852a709c1529cf964b
  | 8, 3 => 0x536d36bc52d9dbb35288adbf526dcb4f5259d3f651e8ca485169f3c25146eedb50a4bc874fb656414f47666b4d654bd94d4d1ae64d1f0d0a4d0926484b8bd0864ad6c4c94a46c8134979bcf2490f85aa48729a87485d335648262bfc47e83f48479eb2bf479b573f475dbbe84732c7a14719203d46710d20462e36a145f21165455186bb44fac76444bce07c4464ac9d43cc67174328eb0143007ac44273a13c426ce2424231548841ee016441bedf3841a5e61041579f7d4127055140fbaa5140656172404f1c0b404bf1993ff68f7c3f6bf1183f3c68383f2f8ff33f236fb03f22939f3f2081f13ef803273ebff62d3e95daab3e8e344a3e050c1e3dd5d1c1
  | 8, 4 => 0x657e3cb1653f8376650d018564fe0ced649c97a1640b0b2163e0daa3637cf86f632cf89862fdb38362e4a824623d59bb61acaf4061aab76f619d587e616e6cfb615fcb71611f4c9560e2837260800df65ffebdc45faa0f485f42f66a5f0070025ecd2f0b5dfdfb1f5df314645d9313835d2251fb5cd9d4965c99a7b05c84385a5c5a729c5c4f4d0e5c0969285bc117205b642e405b4549cd5ad63cb15ab1743c5a718fc25a07587a5a04d7e259e10fc75985c23758d9d417586cdc5d5843cc14583fe4dd5709eed657071c3856f6dacc56cab36256bc14ea5682191155ca6f1f55432b3054faa4b654e7127f54c439e7547a381d53f686ff53af9a6d53a138d5
  | 8, 5 => 0x78684b4e775fe21d76f5200b769239d8767fbeac7656ba3b7610422375835276757c98e9757993917506df3b75001a6b749a9120744b2fc67432ac4a741e585273f5bfea73d8428572de8bd9723112c271ed8a39716e180b712eded37124643070c409cc709f29e06ffb47d66ff842d26fe334a96fdeeb236fc605806ecbe70b6db8b9526db13d6a6d9071996d9049156ce1db266ccba2d86c7230226c6fb5386c21c35c6be59fe46ba28d866aa615616a865dcd6a49ed7c69b050426992b6f76990f250696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d67d1ec95670c27f966a83bea6673a3f3661c891c65a9e554659bd6d4658d4dec6589e6d0
  | 8, 6 => 0x896c9c9e87eccaff87d44ae6879cb8be878bfb7786ca8c49866a8faf85e9baae85618e7785096e75848e7339847d64f5847427a6845f52cd84515c62838f1173834f78638335bccb82fcaaae82d244e08245fc6c81c436db81a96b4a81825f16817a4a498166b81280f867438065600a805cdfa17fdacc907fd0a08c7fc58d287f4e6f717f3218677eb1fcf27e6dab6a7e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137cc8d37b7c9d6db97c64df8a7c5b23ec7c5139427c35fc257bf5a68f7ba151157ba115fd7b9511f57b71e4607b42f7367b34b1e67b0689127a915ed17a7d51517a73dcc57a32246e79eed83c79e4cdcf79413ee278bbf1df789c2ad6
  | 8, 7 => 0x9e2ebeaa9ddc40279d99e6009d74f3089c2db8489b2729919af4a6149a6fb1559a64342499e605dd9980045f99563c299953801d992597cc988a940b973ed5bb971576b396f806e596d0746a96bfd52d96207c38961097e395f6170295a5e4029575775e9510fdda94ba15be94964da39422854893ed392e936e5d7d92e0a5cc92b76c1d924c0e4492271bc39222e770920cf37f90bdf7529073265d904481bd8fd5b8278fac9e2b8f7e85b78ebcff4e8e6174548e2a5d028dbb17a38d8d8c8c8d7050208d6ad0bf8d6196138d217f1f8cf9d90f8cf5db518ca08ee28c564a1f8bfe1f158af104c38ad60a1f8a80765f8a4c21108a31c0758a1e349e89e55ab8
  | 8, 8 => 0xb54ee1f2b4005fd8b3a73663b398956eb359fd8cb30751c1b2f317fab270e6dfb1c03c6db1b9b89cb1835a13b0def860b07988ffb066533bafb0ccd5af18598aaed3962eaec60e88ae42d19aae0204a9adeac070adb40031ad59fbe6ad2b887fac905a35ac03c689ab8343f3ab658904ab31a285aae6729eaa8f5ebaaa57ed2baa179779a9dcb0daa9167427a8cdcb30a87d0737a854886da8249728a7d6ccb2a7b6a8d1a7b45779a787170ba7451c10a707e295a624e046a503ab16a44f8f04a4219285a3bc95ada31aba40a2856c09a2801d8da1f93924a1b7ccb9a11191f4a02f27be9f796eda9f665d639eb0b8559ea809f79e937c8b9e7fde839e6b3734
  | 8, 9 => 0xc8d4d1d4c88e04d1c8200e9bc7b2b977c77f12c8c74fc98cc749d4ecc6ff1725c6961c3bc665ab70c5d12534c5b466f5c56e85b2c51ebd74c4fea445c439c78cc401c7bcc3c94e1ec3951c46c319c056c2f82f95c28895cfc2838668c25b793ec24ca125c2054b3fc1c961a3c1a17268c1905420c1162fb5c0b1d38bbffa6377bf932072bf604b5fbf344d4bbf203be4bf043721beaa9bedbe46a967be137c31bd29a123bcfc50b1bcb2b5c1bca839f7bca76cc7bc493651bc2f8825bc1bf5eebbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba0d321fb9797ea2b94a71c2b91526ddb8d96746b873dd03b7687b7fb6e1f9a3b6ad522db5f3d32a
  | 8, 10 => 0xd9ce1a0cd980a4dad965f631d902d596d8a178c2d8a058a1d85ec19bd7202886d70629ebd6d9413cd5a17579d5785759d56e1b5dd4faffb6d4a765cad4a43cbbd4950c5cd399d939d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed2239776d220727dd18f0176d170931fd1300d07d12c9509d0c5d5bfd0a58c92d0a04b2cd037d80ccf3c511ccf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cdaa8891cd2c68a3cd12eb77cd087d4bccf7257bccf611f9ccc2315bccaea0ebcbf8a2e1cbc2a3a1cb82b72ccb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dca61dc07ca247a61c9a9074bc9723d2ac93813c2c8df9ade
  | 8, 11 => 0xf0fd7c3cf0ec9208f0cb414af0ca0198efced22eee9ef714ee7ae469ee43f5cfedd61869ed4cb68ced407379ecdca221ec49cb77ebbf6fd7eb9a0147eb94363cea52f08fe9b49d18e9b0e5b2e98d012ee92179cde90c618ae8b74285e7919837e7484ecae6c9add1e6b6c017e682d354e5e6e061e5ca1755e5b9d19ce5b3348ae59bb07ae548998ee4f1973be48b24f7e42de242e3e7eb29e39c45fae37423f2e3693597e2b31bb3e2699555e1daa23be1b418c1e11b01c6e052c65fe02ff8c6e0183b01dfdc66f4df752a01df3041e7dec9a6b6de2301cddde4342cddcd7784ddcd5c28dd82e64bdd4e61d9dcae7700db22e5a3da67937eda3e4308da3bba91
  | 8, 12 => 0xff4ee851ff42f187ff1600c5fe4a5a22fe2600bafe02d276fdcbb131fdae81a5fc481500fc1715cdfbb07c3ffb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa15893bf98822def9305a69f8213c27f7e6f7f4f7cc7253f7c38884f7984b9cf76ac41ff6ba45b7f6b1a46cf6775773f65a6128f6288c93f5cfbdb3f50052a3f4ea3e47f4d53b27f4c26ffbf4985f28f42ebc7ef3f7ad9df3b5d1abf3481209f2d2750bf29d48ebf284aa95f2721ab8f1585dc2f110d2ec
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20000060484201000004148420100000254842010000046015201000000008410500000000000060000030084201000002110020100000054842010000000000003000002100e20100000210c020100000068842010000043484201000002100220100000000000010000021012201000004601520300000214842010000021080203000000588420100000000000040000046484201000000000000000000454842010008446015301001d9211003010018146484301000000004010287484460154010000000040100
  | 1 => 0x42084201000000001210300000000c0101000002100a201000000000e1030000000012101000000008010300000000151030000000006103000000000a1030000000002103000000001510100000000021010000000016101000000000e1010000000100101000000001610300000001001030000000000005000000000a10100000000061010000000084103000000000000700000000841010000040084201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1000
  | 5, 0 => 0x1c0007007185004000004083002
  | 6, 0 => 0x5d654924d00a0144c94892402512500073ce34c2ca2481c7
  | 6, 1 => 0x75d2496d35800162dc2c75006c724a39200924729a640198
  | 6, 2 => 0x68924958d0002c769425079624801a5091ce68b25f00725e
  | 6, 3 => 0x10a2db1dc6497c02891de5ce1c02892491c024b3071c000e
  | 6, 4 => 0x24069751c2d328d5074174892c924b25a0201c74c03871d0
  | 6, 5 => 0x2535ce2c72496d6009
  | 7, 0 => 0x2423e72662475495627e57e424f24f2492638a1647549547
  | 7, 1 => 0x887259ae1649a001e37e6aa9647689a233c955556589a1c9
  | 7, 2 => 0x1c7b62a95ae6647889647662a49255262b227e29a61e6989
  | 7, 3 => 0xae6861c26266889bdf8a1b898a36501d53e82618a1895987
  | 7, 4 => 0x9871e62478c025f26b65f262249899b6154f9c98a2649261
  | 7, 5 => 0x24f1c7949c071c9240c15b9992a2718498c9847547266249
  | 7, 6 => 0x987649d591ed1df7ef1f43d98899aaccfca726f1e22c9889
  | 7, 7 => 0x91f2693e3840c2d26268f6733c7da53c97c9847ba6a093e2
  | 7, 8 => 0x1c9657aa2db499598789f6599957ec1c72493d9665c09995
  | 7, 9 => 0xcc9a322591ef8491c97c7277547a216769a1899adfc551e1
  | 7, 10 => 0x1e8268dc78a1bb0262249a498471d57c72723cf2622897d5
  | 7, 11 => 0xc673f4987247259249674a99247947bc71d9670ac97c77c7
  | 7, 12 => 0xddf7f284fa221c985527000f66625f249c478493e41c9249
  | 7, 13 => 0x54fc4b8a29098c7ae7be21c7db49a18a91e2cc9b807ea262
  | 7, 14 => 0x559ca3887aa66ab2472594e889fb499951eba9f5491c9999
  | 7, 15 => 0x64925f2558891c7b6698f1d98c725f5669ac9895491c98a2
  | 7, 16 => 0xa221e22591c92c92666778a68551f03e62593f7249b2d887
  | 7, 17 => 0xde67d58402472681f1cc02492668a72559b42479892d51d9
  | 7, 18 => 0xdb08a33e28e66957c79b388f1c726525564791f8891e2262
  | 7, 19 => 0x8892476629ab2677df6497d9662b8f8b43e51c9273a8f992
  | 7, 20 => 0x549b5f547989c648556691e2c099956548af1c98a27e1c74
  | 7, 21 => 0x24f1c71d59aa269266262d095591df3cf3c92668998a1c95
  | 7, 22 => 0xdac24756d9a66498b26611f0847659262571ae2599be61c7
  | 7, 23 => 0xc0965cce255a989249c611d9a096899a32492637d51c0247
  | 7, 24 => 0x249a22d151e686226665a1e68879898c73ec54f8b7919887
  | 7, 25 => 0x8491e11f76593c97f21c924fc4fcb164f649263249663a8e
  | 7, 26 => 0x24f6623c91c9b099873e227088d2769ed5479a5b723c764f
  | 7, 27 => 0x8b7dc7987249cc9247247249e347cf249d991e124964f2e3
  | 7, 28 => 0x2557c91c7847ca27c91d925f1e91c9c6299f1d5c5f247259
  | 7, 29 => 0x6492497c789989aaf3669bf72552599228879a23c9b5526e
  | 7, 30 => 0x24966f98786424795f54988fae25622768875631c76668ea
  | 7, 31 => 0x2e126291a263549259a771e21e23c78a1262b6625926484f
  | 7, 32 => 0xadfcaf1c925f9e13c956a2552597a8859ba284924725525f
  | 7, 33 => 0xac95498b69a61c92493091f43c71cf1c988966d9ab8a5847
  | 7, 34 => 0x9a61c91d91e1cd90071e1649659b09989b5fa09c31247849
  | 7, 35 => 0x2495498ae2e266c9e12492761d95592477d5ad93f41c9c99
  | 7, 36 => 0x25a64926f1f37cfad52478e81cfbc7a1526f7c91d5266663
  | 7, 37 => 0x8a5da69aec73a1f1c91e2666d091d91e21c98872663c765b
  | 7, 38 => 0x37566bdf2e23d954f661
  | 8, 0 => 0x1d53cf995574bd598954f3e68991cf3c76471f3555c19266
  | 8, 1 => 0x3c99a23c91d5c8f555d2798f9a85493f31cf669b312667c7
  | 8, 2 => 0x9a2255a199a29953e28991c96623e65623c7655ad51d99e6
  | 8, 3 => 0xd1956664954f3e11f7561c093d93e69a28a29491c79c91d5
  | 8, 4 => 0x555c8f6766558899893e625588f54fa59c4f5498e2887dc7
  | 8, 5 => 0x5663c924f3c95499a2c263d5249b0f56c555ad55471c93e2
  | 8, 6 => 0x9a6562c4f9877cf8993d93e68f43e62591cf64f54f9a28d5
  | 8, 7 => 0x6499091d99b43d99591e59b0649572de28a21e298f90f255
  | 8, 8 => 0x255a4fc0f8895723e93c956a1c73e6662655649db1be2655
  | 8, 9 => 0x255ad5c4f549b95ac95491ed7f45558992778622553c764f
  | 8, 10 => 0x2625662496491d96559958661ef659566989bd9549247b89
  | 8, 11 => 0x649ccf3e22559a424f3cf8873d56499ac65954f2779953c7
  | 8, 12 => 0x1e83cf25554fa191c93ec3c965555956a5623e61d91e11eb
  | 8, 13 => 0x5669553d53cf2661d556d576b628d9272649276a951c9dc7
  | 8, 14 => 0x9478959ee8a21e76495493c724f5472591d56473d98a298f
  | 8, 15 => 0x549ac73e22496735628899a224f54988724f2553e998f24f
  | 8, 16 => 0x3ea64fae8b951ea9871e39a29195623e41d52699893d58a6
  | 8, 17 => 0x6621cf26d5475621ed24f7d51d53c92493d59af2553c9899
  | 8, 18 => 0x3cf255995c152628d51e62766702492491c92493e68b1266
  | 8, 19 => 0x5733cfc476765739953f13d5d2625564f5598a2a348a2666
  | 8, 20 => 0x9951ef1c72478d53cf555ca63d5899b87566562c99889889
  | 8, 21 => 0x5492615493e65553e6cd58678955558a23d53c725988f1d9
  | 8, 22 => 0x262a09562262877aae24fdc93e254988788f5633e4947c09
  | 8, 23 => 0x64f98f9893e256a3d51d526d562649889264b071cf3c9bc9
  | 8, 24 => 0x3cf3cf2471e73e1549bed2553cf6551e625554fb8f5551d5
  | 8, 25 => 0x3c99893d93e52473e8559
  | 9, 0 => 0xf3cf54f5555553cf555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 5 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 6 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 7 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 153 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 153 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_976 : ∀ i, 976 ≤ i → i < 983 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 983 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))))))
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
private theorem z8_640 : ∀ i, 640 ≤ i → i < 645 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 640 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 645 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 51 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 51 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938387923861585453517897728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99865__k11_aux

theorem PEqualNP.Outside.V_meta_99865__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938387923861585453517897728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938387923861585453517897728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99865__k11_aux.upper, PEqualNP.Outside.V_meta_99865__k11_aux.lower⟩
