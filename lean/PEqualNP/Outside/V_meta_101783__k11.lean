import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101783__k11_aux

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

def dom_89 : Nat := 0x30303030000000003030303
def goal_89 : Nat := 0xffffaa00ffffaa00ff000000ff000000ffffaa00ffffaa00ff000000ff000000
def roots_89 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffeeccffffeeccff000000ff000000ffffeeccffffeeccff000000ff000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xeeeeeeeeeecceecccc00cc0000000000eeeeeeeeeecceecccc00cc0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffaaaaffffaa00ff000000ff000000ffffaaaaffffaa00ff000000ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfefefefeeecceeccfcf0fcf000000000fefefefeeecceeccfcf0fcf000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeeeffffeeccff00cc00ff000000ffffeeeeffffeeccff00cc00ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffafaffffaa00fff0f0f0ff000000fffffafaffffaa00fff0f0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcfcffffccccfff0fcf0ff000000fffffcfcffffccccfff0fcf0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffefeffffeeccfff0fcf0ff000000fffffefeffffeeccfff0fcf0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_89
def pairsG : List (Nat × Nat) := [(8, 24), (9, 25), (9, 73), (16, 24), (16, 80), (17, 25), (17, 81), (64, 80), (65, 73), (65, 81), (72, 73), (72, 88)]
def r1sG : List Nat := [8, 9, 9, 16, 16, 17, 17, 64, 65, 65, 72, 72]
def r2sG : List Nat := [24, 25, 73, 24, 80, 25, 81, 80, 73, 81, 73, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18731447701528, 71541426034768]
def xsM : List Nat := roots_89.map (· &&& dom_89)
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x840898a8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c000300030000000000030003008080808000000000808080b0303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 90 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_89 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_89 == dom_89) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_89 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_89 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_89 roots_89 goal_89 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_89 goal_89 := by
    have h0 : isConstB dom_89 goal_89 = false := by decide +kernel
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

end S_89

theorem low_89 : Lower dom_89 roots_89 goal_89 5 := S_89.noCircuit

theorem low_91 : Lower dom_91 roots_91 goal_91 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000c0c0c0c, 64, 66)] (by decide +kernel) (by decide +kernel) low_89

namespace S_107
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (40, 42), (41, 43), (41, 105), (64, 66), (65, 67), (65, 73), (65, 97), (72, 73), (72, 74), (96, 97), (96, 98), (104, 105), (104, 106)]
def r1sG : List Nat := [2, 3, 9, 10, 10, 11, 11, 33, 34, 34, 35, 35, 40, 41, 41, 64, 65, 65, 65, 72, 72, 96, 96, 104, 104]
def r2sG : List Nat := [66, 67, 73, 42, 74, 43, 75, 97, 42, 98, 43, 99, 42, 43, 105, 66, 67, 73, 97, 73, 74, 97, 98, 105, 106]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [45231395914282]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000f0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e07f80cc383e0003dec0ed9cdff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e47fa8cd3abe546fded5ed9cdffcad7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000303030300000000, 65, 97)] (by decide +kernel) (by decide +kernel) low_89

namespace S_111
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 44), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 36), (33, 37), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (40, 42), (40, 44), (41, 43), (41, 45), (41, 105), (64, 66), (65, 67), (65, 73), (65, 97), (68, 70), (68, 100), (69, 71), (69, 77), (69, 101), (72, 73), (72, 74), (76, 77), (76, 78), (76, 108), (96, 97), (96, 98), (96, 100), (104, 105), (104, 106), (104, 108)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 41, 41, 41, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 76, 76, 76, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 73, 42, 74, 43, 75, 44, 45, 77, 46, 78, 47, 79, 36, 37, 97, 38, 42, 98, 39, 43, 99, 42, 44, 43, 45, 105, 66, 67, 73, 97, 70, 100, 71, 77, 101, 73, 74, 77, 78, 108, 97, 98, 100, 105, 106, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45231463023146, 76016882164833, 114397146589762, 38548493902890, 83623703955778]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57b2502c
  | 6, 0 => 0xb1606fc2b0028674a8489e0aa3f1d6579bd582706bd497412c92a790
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa00ff000000ff000000ff000000ffffff0000ffff0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000cccceeee0000eeee0000000000000000
  | 0, 1 => 0x33330000333300003333000033335555000055550000555500005555eeee0000eeee0000eeee0000eeee0000000000000000ffff0000ffffaaaa0000aaaa000000000000000000000000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4327d564321c56432b156a432176432159632178564217656
  | 7, 0, 0 => 0x4321756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cee71b36728707fc1ff000fffffff000000003f0003fff00000e3e00f803ffc000e7c0000fe0fc0000007e3c7bcc0073800000000
  | 0, 1 => 0xffffff81c38433ff8c463932635001cee7fbf7fec00003ffffffff001ce0000000000fffc000fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24bcee71b36728705ec16f000fffffff8492a568ff84a3fff56a5ce3e84fa43ffc024e7c144bfe0fc494532fe3c7bcdb7f7e124a95a3
  | 0, 1 => 0xb6bacd01c384336d0c4639326356dfdfeffbf7fec00001edb56a5c24bce84122460807b5c000a95a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8166842f1a971b4c12cbb948
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_107 roots_107 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (40, 42), (40, 56), (41, 43), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 66), (64, 80), (65, 67), (65, 73), (65, 81), (65, 97), (72, 73), (72, 74), (72, 88), (96, 97), (96, 98), (96, 112), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [2, 3, 8, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 33, 34, 34, 35, 35, 40, 40, 41, 41, 41, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 65, 65, 72, 72, 72, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [66, 67, 24, 25, 73, 26, 42, 74, 27, 43, 75, 24, 80, 25, 81, 26, 82, 27, 83, 97, 42, 98, 43, 99, 42, 56, 43, 57, 105, 56, 112, 57, 113, 58, 114, 59, 115, 66, 80, 67, 73, 81, 97, 73, 74, 88, 97, 98, 112, 105, 106, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45128318272042, 71516360415305, 114564648356162, 19835254819096, 12314768132394, 114568441501776, 45300115391018, 114397146589762, 71687486456417, 12314766561304, 114568946849872]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 71
  | 7 => 32
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2eedbfaa
  | 5, 0 => 0xed324291e644da08d8116ce3d7867835d348239f98c13c87753288fa6d4455176a97a8365360456b2852bf2c13d95ce1
  | 6, 0 => 0xdf0605d7defd90cfd717d1f4d4cce91cd46b2513d0eb77b7ccdeb539cb1180a7c2e0e9d6c19369e0c11bfd75c015c6afbc72156cb84c1055b82792ccb37edee2b23eb45bae29c769a394ede8a0659447a00b38fa9e5110449de363519662dc6195f52f6e956147db90c94cf58edd92938e2dc6118c6510fe83d3314b81d0377d80aa256e7dacd9be7d3b66707c11cded7373bd037335fce15ebc9a965e1dbdaf5548aee3510399834b4ae38043c44d2d435caf9d41e4e9c03cf7e42b3c8a373838c7d61c37abcd0531c8db5f2f3cf4a12a91b45b263001381dcb418515e31ce815dd0da2133060c10868e51506f8bd6406381e05012ff42d00c2473a00036e50
  | 6, 1 => 0xff3c51d0fe6b19b2fbf8fdf6f701ac0bf3ef82caee0e3d00e9f1b767
  | 7, 0 => 0xdf0605d7daef8eb2da6193ead717d1f4cd1a0691c8bc1351c2852d10b313b80cacf257f6a097e2039f9a649692263c0990717f2f7dacd9be60d528e860128e28569c0c2d4b992bdd41e4e9c0418bafcc3f074be339f6e671344d27062a4cf9df2748436a202033551fb286621a1e1dce17019fdc0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e5050505050505050505050505050505f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf000f000f000f000f000f000f000f00f0f0e0e0f0f0e0e0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef0f0a0a0f0f0a0a0f0f00000f0f0000
  | 0, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aa000a000a000a000a000a000a000a00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0a0a00000a0a000030303030303030303030303030303035050505050505050000000000000000000000000000f0f0000000000000f0f0000303000003030000030300000303
  | 0, 3 => 0xa0a0a0a0a000a000a0a0a0a0a000a00f0f0f0f0f000f000f0f0f0f00000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0000f0f00000f0f00000f0f00000f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00000000f0f0f0f000000000f0f0f0ff0f05050f0f05050f0f05050f0f05055050505050505050f0f0f0f0f0f0f0f
  | 0, 4 => 0xf0f0a0a0f0f0a0a0000000000000000a0a0a0a0a0a0a0a0808080808080808e0e0e0e0e0e0e0e0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000000505000005050000050500000505f0f0f0f0f0f0f0f0f000f000f000f00f000f000f000f000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d
  | 0, 5 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f000f000f0f0f0f0f000f00f0f0f000f0f0f000f0f0f000f0f0f001010101010101010101010101010101a0a0a0a0a0a0a0a0a000a000a000a00a0a0a0a0a0a0a0a0a0a0a0a00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x81291114304a40450c228f114e08d0405382201114e3411c050c2044314b0c204a50c908111432011c450c204611430811445
  | 6, 0, 0 => 0x2ce6cd047634728f68460c204728463993411c4660e3411c4638d5c7584638234110c63411ca44462ce08d04a638908d04462ce341187654e3411c4638d047504638d2933c460cd1ca3c4638d0471126
  | 6, 0, 1 => 0x38234a3c4638d047144654b38d047638d0477c463411c5684638d1873c4638d1c53c4678d04728462ce3411cc60cd0461c463811dc10c638d05d1c462ce04729c638d1ca3c4638d0454c460cd0471446
  | 6, 0, 2 => 0xce081284638728f704639b3473c4638d0471256382901284638d05310c60cd04710c62ce34129362c33411ca608d04a684638d0478c4638d04a404638d8872a16381293704638d0601c4639b3414c46
  | 6, 0, 3 => 0x38d04710c60cd04a4c462ce3411ca63411da10c63893411c4638234118462cd04729a638d047a44604729c684638d047a0c638d047127638d1cf10c638234114466cd04768462ce34728f638d0479846
  | 6, 0, 4 => 0x38d047ac4638118770463883411c4600308128452ce3411c5638d047a8463811c57046
  | 7, 0, 0 => 0xd04729a118e3411ca144700e34728f11b038d047284738d06f1ca11ce36e04728472ce3411ca11ed38d047284738d04729611c038d04a4c460033411ca118e3411ca3c4738d04728485ceb0d047284738d8811ca11ce3570472847
  | 7, 0, 1 => 0xe3411c4318338d04728473823411ca11c02ce3411ca600e04729c118e90d047284700e6cd04711b138d047284738d04728431ce3411e8284700e08d04a118038d0461c4639b3411ca11c038d047144600e3411ca118e3411872847
  | 8, 0, 0 => 0x38d0472846
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e00f787e30079f9cffe7fbff866633198e5fffe000000000fc01ffffff8000001fe0f7ffe3e38001f0007fc0078000000000
  | 0, 1 => 0x1c7ffe0fff803fc01ffff800000001fe007f80000780000000000001fffffffff007999cce671a0079ffcfffffb0079fe007f800
  | 0, 2 => 0xe3f999fce67fe000001c0007180079fffffffff0079980066000fffe1ff08781cff8600000000003fe0000007fffffe01f08001c
  | 0, 3 => 0x199cc80718ff81ffff800000079e00f787e3fffe01ff807ff0079ffccfff1a03fe00007ffffff87fe337f8e5ff87fffffffff
  | 0, 4 => 0x780000000000079800c607020078000000000fffffe007f800ff860033000e5fffe01f0007fce380000000000ff87e63f79fe7
  | 0, 5 => 0xffffe00f787e3e381e1ff787ffff81ffff807fce381fff07fffcff86063001804007801c000718007999cc80000ffff99cce671a
  | 0, 6 => 0xffffffff80000fc79ffffe671a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x490be05f787e36dfbf9dffe7fbdb066633198e5ffff550ad5493fe65ffffffb6cdb2ffeff7ffefe390abf52affcffff550ad5493
  | 0, 1 => 0x1c6f540ad5003fc41ffff802409225fea07f92c24f91108c44120000aaf52ab6c24f999cce671afffffffffffffb6fdffa8ffd3e
  | 0, 2 => 0xe7f9bbfdeeffe209089c42271824f9bbfdeef7e24f99988e651ab6f41fa08781cdb06440211081019a00000049324d0010080010
  | 0, 3 => 0x24d199cca2718ffd1ffff806d06dfbf15ffc7f36dda015f806d3b6fdffecfff3e03be00007fdbfdb27feb37f9eddb06eef73bbed
  | 0, 4 => 0xb6fd5508d541224f9914ce47126dfb510ad4493ffffffaaffdbf49020013000c1fffffffffffffe390010000490db0fe67f79fe7
  | 0, 5 => 0xfffff55ffd7f3eb9bebff7afffffd1ffffaaffcf3b5fff57fffc920406200180424f999cce671a24f999ccc4612ffffddcef779b
  | 0, 6 => 0xffffffffd56d3fcf9ffffe675a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 50 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 50 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 50 then wireAt i else 0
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
  | 6 => 43
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfc153af2f4f5115fea7f7735dd4895a6cd1a0691c2852d10bad819c4b71ac66cb1f9aa309f9a64969edcd323927b31d392263c098bf7640b87ed1f4e849e699d84574ada81628a8a7a82c5b962b20a186191650a60d528e85e77c2105d22ec495b6882f0569c0c2d52ff57d2517146764eb1d2f34819b5bd390251452eca0ab92adad744291c484a2646248025f99cd3202033551ff75add1fb2866215e7169a0bdf423f09235394014a68be
  | 7, 0 => 0xe388f41bce6c705ec89013689c90aff18dcd670d8048d7967d4e94aa5f6186d85ae762a94e9cd5043a0d165434901c9631d42deb23b408a911d9147d01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4b4a128611834aea
  | 6, 1 => 0x26a84a
  | 7, 0 => 0x18241ab4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 3 => checkCutEntry dom_89 roots_89 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 24), (9, 25), (9, 73), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (16, 24), (16, 80), (17, 25), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 36), (33, 37), (33, 97), (40, 44), (40, 56), (41, 45), (41, 57), (41, 105), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 80), (65, 73), (65, 81), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 73), (72, 88), (76, 77), (76, 92), (76, 108), (96, 97), (96, 100), (96, 112), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [4, 5, 8, 9, 9, 12, 12, 13, 13, 13, 16, 16, 17, 17, 20, 20, 20, 21, 21, 21, 32, 33, 33, 40, 40, 41, 41, 41, 48, 48, 48, 49, 49, 49, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 76, 76, 76, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [36, 37, 24, 25, 73, 28, 44, 29, 45, 77, 24, 80, 25, 81, 28, 52, 84, 29, 53, 85, 36, 37, 97, 44, 56, 45, 57, 105, 52, 56, 112, 53, 57, 113, 80, 73, 81, 97, 84, 100, 77, 85, 101, 73, 88, 77, 92, 108, 97, 100, 112, 105, 108, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [23146741190680, 76042618872929, 76077113287777, 114440096258128, 22317813025048, 54053326115864]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb402c0c8
  | 6, 0 => 0xd61221bdab927ca78b6345505c549113328aca9e159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444444444444444444444444444473332222333322223333222233332222cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33332222333322220000000000000000
  | 0, 1 => 0x33330000333300003333000033330000000000000000ccccccccccccccce222222222222222222222222222222200cc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x421ac56b4321a6431a956432158643217564632156
  | 7, 0, 0 => 0x4321a56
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
  | 0, 0 => 0xffe311c64731940073bfe6fff9afffff000000003f0003fff0000000000fc03ff0038f8000f8003fc039f00003f0f8c0073800000000
  | 0, 1 => 0x3ffffc0ff003ff00000ffffffffc0073b8e6e339a1c1fffc1fff00c0073800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb4311c6473196d7f7fff6fffbefffff92124a843f84a3fff4814391495fd43ff2b38f9092f8257fc4b9f024aff0f8ed7f7e48492a10
  | 0, 1 => 0x1bada80af00353000006dedb57bc92f3b8e6e339a1c1bdb41f6a00c92f3a08482210
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0c3e03a5073bf584e13568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_89 roots_89 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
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
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 42), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (16, 80), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (34, 38), (34, 42), (34, 98), (40, 42), (40, 44), (40, 56), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 66), (64, 80), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (76, 78), (76, 92), (76, 108), (96, 98), (96, 100), (96, 112), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 10, 12, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 34, 34, 34, 40, 40, 40, 48, 48, 48, 50, 50, 50, 64, 64, 68, 68, 68, 72, 72, 76, 76, 76, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 42, 74, 28, 44, 30, 46, 78, 24, 80, 26, 82, 28, 52, 84, 30, 54, 86, 36, 38, 42, 98, 42, 44, 56, 52, 56, 112, 54, 58, 114, 66, 80, 70, 84, 100, 74, 88, 78, 92, 108, 98, 100, 112, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [55036082395178, 83657612204112]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc00fff8000000000fc07fe000e3e0038001ff0039c0007e1f0e0000e07719cedffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe10fffa40a46914afe07fe530e3e04ba12bff04b9c251fe1f0e24a5e0f719cedffff904495089
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (33, 37), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (41, 105), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (64, 80), (65, 67), (65, 73), (65, 81), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (72, 73), (72, 74), (72, 88), (76, 77), (76, 78), (76, 92), (76, 108), (96, 97), (96, 98), (96, 100), (96, 112), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 41, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 65, 65, 68, 68, 68, 69, 69, 69, 69, 72, 72, 72, 76, 76, 76, 76, 96, 96, 96, 96, 104, 104, 104, 104]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 24, 25, 73, 26, 42, 74, 27, 43, 75, 28, 44, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 80, 25, 81, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 37, 97, 38, 42, 98, 39, 43, 99, 42, 44, 56, 43, 45, 57, 105, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 80, 67, 73, 81, 97, 70, 84, 100, 71, 77, 85, 101, 73, 74, 88, 77, 78, 92, 108, 97, 98, 100, 112, 105, 106, 108, 120]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [56139905767466, 114646841893985, 75931421059650, 45300182499882, 75965342554192, 75931588827209, 114565120871704, 83623703955778, 45145680651306, 114568946854466, 45145565250090, 12314058957866, 24250548308248, 114568945277040, 75931117033545, 56140681529642, 114397146589762, 75931117036621, 75897059748418, 76085600076385, 75965780793425]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 55
  | 7 => 476
  | 8 => 430
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfe010d0df4c312b7f437e1cfede866fee8419fc5e541f408df4548b4d7c46077d4beed01d25e1e0bcea29d38ccd2b356cc69489cc285e961c21c1dcec08c763eb96108cfb6a3ad82ad657754aa6a22e1a0f0b7ea93bb2ccb8b72df2388056a0d8780eb3a86cdbd777ad34f35782592517747ab7376ddca62760a24f869cd284a600fc13a5e7dc2115e0cd01e59947e8d58f74c15524ba1964a722e71400fe4773d184b7f377721a933a955e6336207f63265fee830d6b87e2fea4be82fdf7e9c2298d2d21f4862ec1de3bacc17f6bf5a1661155e08d43d60077d87f1
  | 7, 0 => 0x283e128927daf619274327e3272ca4862690bff92686edaf25f32dae2557a55d24ee0a3e2456bfc223b2d78a22c02b9a2224a684208cfc252086e9f01fb278471e7f42f01e6a2cb51e4bb9171e40eba91d01ac191cd5ccc51cadccc41c1b4f211b4ae3291b06643c1abab8251a9649ed1a680dbf190d62d6179f56e0175808f016d2a805152e3375137d159a12a12680124bebdf1170a81410efadf710cb24df102d92940edc26a30cebf57e0c18f2de0b37ca880b2f9cd70b1cb17b0aec1de60ae6d7e509ecdd2d09e56f44092e377c08b920dd0891d3ec087b508f08188a68079bf5080693111505f4b6be053f4afa04e2684b049cc46f01d9bbc60151c799
  | 7, 1 => 0x48d1af4748471d16446036eb44376a15434e2aa442b626ee42632f3e41c1df4a417fc09441199322406abf2a4062af313ff1df053f61959f3ea2494b3ea0d5ee3e7243073e64f3fa3cf23fa03ced208a3bb7bdcc3b6da702395d73d2395b1a33393e29753904278738b4604b3782deef36c9134d36b7538a36b4acd836ae2358367ea9753652973f364a85543524f82634dbcbf634b1ebf234126f5e328181fc326242f330fc9c9530f9838730c18748303956f42f2ce4cc2edc79862ea2529b2e2d98992d72c6fd2c381aa62c1954252bba257a2bb16ccb2b6264c42b57f9062aff62512af0ac1f2adb17f52acbe8192a9d141729e34875295b6156284b8a6b
  | 7, 2 => 0x6a6224486841a67f680d4dc567a26e0d678367c866e9484066028f3c65392d3d64bb477c6482279c63e7f167630cc356630a18df62e3217f6200f11861ecd3a161c56d4a61b207b26105ed175f97c6c95f539ebc5f1c13215ee5f0345ed23b835ec9502f5e0501665ddd122b5d501d965c6f06355bfa40e15b5bdba75b4b4ee95a9eb6445a9d9cf05a3f1ea55a25d20559fde2ca59e6eac658d23770577cac46571f670656b389355525312454ff352254f6dd8c538467aa52b2bba4529eb8125066d3f14f8194784eda0c784ed3e7264ec9c2a14ddc67e94d974eeb4d1d86654cdeec904bec6c984be803844b49022a4aa167104a77870c498c6bec48eba986
  | 7, 3 => 0x88bac78d8710474286e88a9886d2dcde86a6bff68698f62585325e86847892e4842f8c8e836a57f883337b9382c7909581c1eef581b218408150ff1981039ef480fa3ff2809a223980992f3d80526dbb8022a2eb7f570ff07e8f65687e5bbcb07caee35a7c8e66227c7cab337bd4fcb57b92d5907b2246947a9af9cf79f31e18799459167900e4d178d247fe78af36c177f5cd547763229c7759e18377238cbc768628ac763cb072755d61e374c780d973cf131873b3646573a2ad4573803e2a708c04e07063380a6ff9f4c36feafa706fd435046f6c091b6f0d31046e93a4626d7144b56cf2899a6c51769d6c0ef7276bec7d266b12ba756aeacc3e6acca3e3
  | 7, 4 => 0xab1e6490aa6a22e1aa1d5a1ca7cef25fa6c3f978a6a2b598a681b707a67bea5ba586cc79a500c3e0a385af78a3120dc9a2d4b0bba1a8dcf1a1a69e33a17419bfa16164ffa03c146ba024f5469ef5815a9ef1b5419eeef80b9eddb0b79cc227399c6c5b109c5df35e9bea5c069bc9c8119bab27c59aa5df369a323d8799d39a8b988194bd979656a293e5cbe9938c8ace9254013c9248a43491a80fb191a1805b919a97cf91763858913fc5b290fc68cc901717e18f4736618ed61bff8e6ecdf28dc931fe8dc0145e8da15e9c8d4c72af8ce6217b8cb4cfaa8c2d8d838b9bc9e58b34b7658b245c928a11c3458978ff7f897430fa896d434e8937368188dc4f82
  | 7, 5 => 0xce48aed4cdedf9b9cdd53e1bcd7b9949cd2dcdf1cc88d239cc669e25cb214f4fca4f3315c941ff93c861f688c85513e3c7d6f5bac7c56163c6bad0f8c681c795c66424cbc57678aac54a0c4bc5330afec4e76da3c49e94e4c3ec82f8c3aba13ac3246cf4c2f3d15ec242224ec1a7f180c18604b2c17e92afc0147bcdbf0d2c90bda6d551bc7c18cebb0ba955bae25455bace1b3bbacbd0f8ba8d4357b9d79baeb9b17a84b9038fceb89a4bd5b7b5fe2fb78d3159b739b4d9b633bef0b5f12616b5a4d64fb55bb435b54488cab532e75fb48a66c7b4581ccab2de4f3db24ac5edb2115aa0b1f69d32b19a106aaf9c5338ae59e497ae322b3fad11fbb1ac52b293
  | 7, 6 => 0xf0af8180ee587d50edb1d2a7ecfa02cbebadf43beb7388ebeb6b3dcfeaafa8c7e9d2a346e95de944e8555ecde7e1bd1ee78cfc46e6311454e5d574bbe5661d35e5331b8ce4d20265e485ba91e31dc2ace18f4f1fe13c0a65e0f8803fe0a04c60e08fee79e07e1902e02fe6a6df90994cde50faa1dd2b985edd1950dedcc11cffdc198727dc0f8a94dbf4f892dbb49797dbb03f26db57c61ad9541a87d8de652fd8a943e7d7bd0ddcd79fc674d74b9fccd723b091d6b96576d66a4724d5da16e7d545c405d4ac1b9bd4a27a0dd411b917d40d082cd3984e2ad15ac8aad0a2f8ced0916c12d067af74d045cd86cfe8be1fcfb91ec9cf007eb0ce85770ace6bcf8a
  | 7, 7 => 0xffed5e5cffdf9f6aff68985bff3fcb85fddd083afdc784e3fd3cf676fd3b8b21fcd36892fc792c06fc09642efb9fd784fb9b0fd5fb1b8d44fa979d7ffa860c56f9a9375ef9573119f6be1b59f665e77af55246cef51b9b1bf48dc47df4407f4ff2bb3f93f25253aef1bfb4faf175da40
  | 8, 0 => 0x20d44a15201c7a391f598dcd1f233dd11ebe6d631e9031351d6cc1251cf51ab41cca14431b7a5e6c1b2c93f61afe2ed51a8a871e19adf713198c707319056fde18f6971718d249fc185592fa17f479d3179e92531634e8be15c9f8f413e03d4013b9b2991398ef5013525e1412f68416127e08431212504612034bf411aa665d1134d98b10fb98ac10cf47f71088948f100673930fd78a7a0fc3b1df0f4b63b70d7d6c860c96cc030c00dc9d0b006cfe0ab35a530a6e173a0a4627ff0a1fa6d608f35af207c4f17b078c2302072f7f9a0706b2c4069910f804372296039fa6b50335e21d02c61e3b02b2e7c0029f3d03018e46f80177affb01701e9d00cfb35b
  | 8, 1 => 0x4729fcca466ebc0144e8ce4a4464ac9d4273a13c4210a9cf4129e34b40cb00524005044c3fb6052e3ea9d6383e8e344a3e70b6583bef7fd43b6409d33b6203c23ac240543ab903833a292a3239b588833958a0f33804dfb937839df3360eea8235ca05f6357b3705351f28e73517af45340a2dc333fa8a6f331bd8e2330fd5ca330faf92322fe9df316461b0315793512efb36e42ecb0af82ecb07db2de250752dba14ed2c1b908a2b7606152b61d0852adb030f2a709c152a4383fa2a03bd0c29c1469028f77bf628e43b1e283e12892770017727335ae82629e4ba2603f20d25eb3ab6254a64ef25050bbd23d8dc0a23c8f7f122cbe4a522643afd224ab559
  | 8, 2 => 0x6e9f6f316e99fac66def1a866ddf391b6db13d6a6d7021b16ccba2d86c7d91a16c3fb0cc6c2af9786c21c35c696c7d4d6820446d67fe436467c383356734e6cc670c27f966a00faf6633c4bb66337e2b65bf9eef65a9e55465a3f96a658d4dec657e3cb1653f8376641f14036342d33f632cf89862df2e2261c4ca09615fcb7161437d3a60de9ed75ec4e5225e10b92b5dfdfb1f5d220a4f5cf92bd15ccd19515b0a368f5a659f515a4f1bf45a3189ca59ad0f6d58d9d41758afec955863acf85709eed656bc14ea547a381d52d9dbb3528823fa5287781551b693ab4f3dc68f4ef8d9b44ddd2f934d5b0f1f4b7de22048c49ed0485d335647aa86504747e7a8
  | 8, 3 => 0x8f7e85b78f76f72b8d8d8c8c8d7d2b808d6196138d0962348cf9d90f8b313f378af104c38a59084f887fc317887d9a7e881954fa879fc4ff878f7c00873a7812869920c38679d8ee85ed797e85d3cf8785618e7784554d618379858d8335bccb8319792382912c5381a96b4a81825f1680bf2f2980761e008059a252800163fe7f3218677e29b6107dc3de7e7cd1c3137caee35a7be06ce07b6994847b0689127a915ed17a72d5957a55ec897a4a86af79eac4a47824a8177761408c775fe21d7656ba3b7652482575f5044775a33844756a51b37506df3b74202eff73f2d57473f1f2d173e2a59b73d65445739aba4d728000f87014b70e6fe72bac6efb5b9c
  | 8, 4 => 0xb8acea46b655f301b64c94f2b5c96880b4e46663b36f1e86b359fd8cb2aee19fb2840b19b1b9b89cb0aebb04afb0dd90afb0ccd5ad512624ad3efc7bac857047ac03c689abd1ae2faba938e9aaab0016a86d7689a854886da8249728a7d6ccb2a7325707a69ea38aa6132c8fa5b90342a3a5a005a2bcd0bba22ad984a1893cd7a01ea3699f7083209e5286c59e3da5289dbed3489cc887c49b35b8879b2729919a1ae87b99f3538199563c299953801d98a02c339856c76d973ed5bb973ed327971b78fa96bfd52d9676bde995f6170295beaa369575775e9501a08593ef512a936e5d7d9247594f923e8a8f92251e76916cbbed913ca0a8913b18399016997d
  | 8, 5 => 0xe144e1cae0d994a5e0ad28e6e052c65fe02ff8c6e0197569dffc3c88dff6d8e6df995cf2df80c0bcdf752a01deea97d0dd999779dd2676c2dc11c6f9dbfc84aadb6181a4d9997548d8233b4ed7575791d70629ebd64c5e49d6069045d4a1fb70d4029aa7d395ba5ad3261dd9d2ef6187d134612bcfe6e6c3cf7e006acf2bfc21cd8669b3cd75390ecd6a2309cd1adb1fccf611f9cb9ed109cb22ca65cb0bf4d2cacc134fcaada87dca5fb61ac8056c20c65c11b6c57678aac4c3a943c401c7bcc3fbbc62c397ce49c35c2706c2054b3fc1c961a3c1a17268c15b53dbbe3cff8dbda79e73bd343ab3bc96a868ba5dd02cb917cd8fb91526ddb8e99161b8df237a
  | 8, 6 => 0xff42f187fea82cddfe1aa226fd7c02acfcfd74c7fbd7cab9fb615ed6fb443382fa3b72c5f9869c39f9305a69f855826cf7705476f6ba45b7f5d284e5f4eb2b32f4e5aef1f4a87c20f3f7ad9df3af6996f16dda4df1551f9cf0c94cbff0c136c1f02010b5ef602a22ee5c5056edc89cd9ecd2ff23ec02065ceb6e52dfe98d012ee956365ee90c618ae7b46f4be79942e3e7489cb8e715d5c7e56d3d5be5439b84e4f1973be4ee52bee3db6be9e2b31bb3e25122e0e1b418c1
  | 9, 0 => 0xf7e6f7f4ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c45d8fa7be137c31b777c4cfb398956eaa83b7faa11191f4904481bd7be7163e7b9511f56aa615615c19f364586cdc5d4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe419d9378515d593211467593813753dcd120d0f3e0a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccffffccccffffccccffffccccffff5555ffff5555ffff0000ffff0000ffffffff00000000ffffffff00000000ffffccccffffccccffffccccffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f055555555555555555555555555555555ffffffffffffffff0000000000000000
  | 0, 1 => 0xfafafafafafafafaf0f0f0f0f0f0f0f000ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff0000ccccccccccccccccccccccccccccccccffffccccffffcccc0000000000000000
  | 0, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000eeeeeeeeeeeeeeeeccccccccccccccccaa55aa55aa55aa55aa55aa55aa55aa5500000000ffffffff00000000ffffffff00003333000033330000333300003333ff00ee00ff00ee00ff00ee00ff00ee00ffffeeeeffffeeee0000000000000000
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00000000005555000055550000ffff0000ffff00ff00ff00ff00ffff00ff00ff00ff00ffffffffffff0000ffffffffffff0000ffffffffaaaaaaaaffffffff00000000fafafafa00000000f0f0f0f000000000ffffff00ffffff00ffff0000ffff0000ffffffffffffffffff00ff00ff00ff00
  | 0, 4 => 0xaaaaaaaaaaaaaaaa5555555555555555ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffeeeeffffeeeeffff0000ffff0000ffffeeeeffffeeeeffffccccffffcccc0000111100001111ffffffffffffffffaaaaaaaa55555555aaaaaaaa55555555ff00ff00ff00ff00ff000000ff000000
  | 0, 5 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000ffffccccffffccccffffcccc00000000aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff0000ff00ff00ff00ffffff2222ffff2222ffff2222ffff2222ffffffffffffffffffff0000ffff0000ffffccccffffccccff00cc00ff00cc00fffffefefffffefef0f0f0f0f0f0f0f0
  | 0, 6 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffff1111ffff1111ffff1111ffff1111ffff0000ffff0000ff000000ff000000eeeeeeeeeeeeeeee0000000000000000ffffffccffffffccff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00ff000000ff00ff00ff000000ffffffff0000000000000000ffffffff
  | 0, 7 => 0xffff0000ffff0000ffff0000ffffffffffccffffffccffffffccffffffccff00cc00ff00cc00ff00cc00ff00cc00ffffeeeeaaaaaaaaffffeeeeaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00ffff5555ffff5555ffff5555ffff555500005555000055550000555500005555cccccccccccccccccccccccc00000000
  | 0, 8 => 0xffffffaaffffffaaffffffaaffffffaaff00aa00ff00aa00ff00aa00ff00aa00ccccccccccccccccccccccccffffffffffffaaaaffff0000ffffaaaaffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffafafffffafaf0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ff00ff00ff00ff000000000000000000
  | 0, 9 => 0xffccffccffccffcccccccccccccccccceeeeeeeeeeeeeeeeee00ee00ee00ee00aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa8888888888888888ffffffff000000000000000000000000ccccddddccccddddccccddddccccddddffffffffffffffffffffffff0000000033333333333333333333333333333333
  | 0, 10 => 0xaa00aa00aa00aa00ff00ff00ff00ff0055555555555555550000000000000000fefefefefefefefef0f0f0f0f0f0f0f000002222000022220000222200002222ffaaeeaaffaaeeaaffaaeeaaffaaeeaaff00ff00ff00ff00ff00cc00ff00cc00cccccccccccccccccc00cc00cc00cc00dddddddddddddddd0000000000000000
  | 0, 11 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaaee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaaaaaaaafffffffffffffffffffffcfcfffffcfcf0f0f0f0f0f0f0f0ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffcccccccccccccccc
  | 0, 12 => 0x55555555550055005555555555005500f0f0f0f0fffffffff0f0f0f0ffffffff000000000000000000ff00ff00ff00ffaa00aa00aa00aa00aa00aa00aa00aa00ffffaaaaff00aa00ffffaaaaff00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffffffccccffffffff00000000ffffaaaaffffaa00ffffaaaaffffaa00
  | 0, 13 => 0xffffffffff00ff00ff00ff00ff00ff0000001111000011110000111100001111ffccffccffccffcc0000000000000000ff00ff0000000000ff00ff0000000000ffccffccffccffccffccffccffccffccffffffffffffffffaaaaaaaaaaaaaaaaffff00ffffff00ffffff00ffffff00ff55555555555555555500550055005500
  | 0, 14 => 0x11111111111111111111111111111111aaaaaaaaaaaaaaaaffaaffaaffaaffaa00000000000000005555555555555555aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffffffffffffffff0000ffffaaaaffffaaaaffffffffffffffffddddddddddddddddddddddddddddddddeeeeeeeeeeeeeeeeffffffffffffffff
  | 0, 15 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000005050505050505050f0f0f0f0f0f0f0feeeeeeeeeeeeeeeeeeeeeeeeccccccccff55ff55ff55ff55ff00ff00ff00ff00ffffcccc00000000ffffcccc00000000ffffffffffff0000ffff0000ffff0000eeeeeeeeeecceecceeeeeeeeeecceecc0000000000ff00ff00ff00ff00ff00ff
  | 1, 0 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aaccccccccccccccccccffccffccffccff55555555555555554444444444444444aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffaaaaffffaaaaffff8888ffff8888ffffeeeeffffeeeeaaaaaaaaaaaaaaaaeeeeeeeeee00ee00eeeeeeeeee00ee00aaaaaaaaaa00aa00aa00aa00aa00aa00
  | 1, 1 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0fffff0fcf0fff0fcf0fff0fcf0fff0fcf0f0f0f0f0fffffffff0f0f0f0f0f0f0f0111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffffeeeeffffeeeecccccccccccccccc
  | 1, 2 => 0x5555555555555555ffffffffffffffffffffffffffffffffffffccccffffccccffffffff00ff00ff00ff00ff00ff00ffffffffffccccccccffffffffccccccccffffffffff00ff0000000000000000000000555500005555ffffffffffffffffff00ff00ff00aa00ff00ff00ff00aa0033333333333333333300330033003300
  | 1, 3 => 0x5555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeee00000000ffff0000ffff0000ffff00ffffff00ffffffffffffffffffff00ff000000000000ff00ff00ff00ffffffffffffffffff
  | 1, 4 => 0x555555550000000055555555f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffff5555ffff55550000000000000000ffffff00ffffff000000000000000000ffffffffffffccccffffffffffffcccc11111111111111113333333333333333ffffaaaaffffaaaaff00aa00ff00aa00f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 1, 5 => 0xff00ff00ff00ff00ffffffffffffff00ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeffffff00ffff0000ffffff00ffff0000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000eeeeeeeeeeeeeeeeeeeecccceeeecccc
  | 1, 6 => 0xffffddddffffddddffffddddffffdddd000000000000ffff000000000000ffffffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb1111111111111111ffffffffffffffffffffaaaaffffaaaaffffaa00ffffaa00f0f0f0f0fafafafaf0f0f0f0fafafafaff00ff00ff00ff00ffffffffffffffff
  | 1, 7 => 0xff00ff0000000000ff00ffeeeeeeeeeeeeeeeeeecceecceecceeccaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffffff00000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffff00ffffff00ffffff00ffffff00
  | 1, 8 => 0xaa00aa00aa00aa00aa00aa00aa00aaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500550055005500550055005500550055ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ddddddddddddddddccccccccccccccccffffffffffffaaaaffffffffffffaaaaffffaaaa00000000ffffaaaa00000000
  | 1, 9 => 0xffffffffaaaaaaaa0000000000000000ffffaa00ffffaa00ffffaa00ffffaa00ffffffff00000000ffffffffffffffff0000000000000000ffffffff0000000055555555555555555555000055550000ffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 10 => 0xff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff0000000000ffff0000ffff0000ffffffffffffffff00000000aaaaaaaa00000000aaaaaaaaffaaffaaffaaffaa0000000000000000ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeeeecceecceecceecceecceecceecceecc
  | 1, 11 => 0xff000000ff000000ff000000ff00000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc0000000000000000003333333333333333ccffccffccffccffccffccffccffccffffffffffffffffffffffffffff00ff00ffffffffaa00aa00ffffffffaa00aa00ffffffffffccffccffffffffffccffcc
  | 1, 12 => 0x55005500550055005500550055005500ffffffffffffffffffffffffaaaaaaaaffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffff00ff00ffffffff0000000000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 1, 13 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff0000000000ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaaaaaaaa00000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00
  | 1, 14 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0055555555000000005555555500000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1c050703021061b0d031a0900605071918020b617050403020b60504030216006050d030215086050d020914006070a030213006050d03021210605070d110210605070a030f0060504020b0e0060d0c02090b006050a03020908605070603020060504030201006
  | 6, 0, 1 => 0x50a03021200605251918020960507260302006050425030200605072403020060d0302091310605070a0302086050724030210605230d030208622050d030209605070d020e1060d0302092100605071820020b605071f020b006050703021e006050d1d02090b6
  | 6, 0, 2 => 0x70d030213106050703022f006052b03021200605072a03021061c2e03020b0061705070a0302605040302002d6050d1102091062205070d03026050d02090b2c605070a020e00605072b0302006050d030209106052a0329020b6050d032809106050d030209276
  | 6, 0, 3 => 0x50d02090e106050736030200605070d0328106050335020934605072a33020b6320731020b0060d0302090b306
  | 7, 0, 0 => 0x5070d030210600050d02090e003470005430d0302091070005260d03020900700050d0342090041700051802090b3f40700050237090e3f00700053e0d3d020b00700053c070d0302007000d0302093b1300700053a03020939007001c320703020b007000d030215091300700050d0302370910700050d02380b0e00700050335023709007
  | 7, 0, 1 => 0x5070d0302003470017050d0302482d700490d030209014b70005070a0302002d70005250d03020910700050d03024a090070049050403020b00700053a0d02090e0070005070d020e002d70005071903020b00700053a0d0302480070005470d46020900700050d0302450b0071c0507030209002d80005074403020b0070005250d180209407
  | 7, 0, 2 => 0x1c0503020b1200700050d1102370900700050d03025101007001705030237093f700050d0302090050700050d0302374f00700050d0302164800700030209013f1300700050d03024e090070005430d03024d007000d0302094c13007001c050a0302090070005070a03020b0070017050d02090e2d70017050d0302380b700050d03023816007
  | 7, 0, 3 => 0x50d0302090056700050d03024839007000d1802090b13407000d0237090e130070017053a0d030209700050d03020112007001705070d03022d700050d1802093b00700050d0355090b0070005070d0302091070005430d11020900700050d030212540070005070d53030200700050d0209160e00700050d5202090b0070017050d030209347
  | 7, 0, 4 => 0x5030209623f0070005070d03021600700610d0302090b0070005250d11020900700050d02090e390070005600d030209007005c050d0302095f700033502090b1300700050d5e025d090070005072a030237007005c17050302093f70005070d035b0b007005a0d0209590e00700490d02090b0e4b700050d0302580b08700050d5702090b007
  | 7, 0, 5 => 0x5072a1803020b70017050d03020916700050d0302096700700050a0d03024800700250d02090e1300700050d02510b0e00700070d030237130070002090b0e3f1300700050d036609002d700250d030248130070005070320020b00700050d02090b65407000543072a030200700050d5e0264480070005630d0302090070003020b483f13007
  | 7, 0, 6 => 0x50d0302096e00700050d1802090b6d700170d0302370913700050d020b0e120070032250d6c020900700052a0302090b08700326c02090b3f0070043070d03021300700050d6b3d020b00700050a0d02090e00700050d0302096a417005a070d0302590070049070d03020b4b7001c050703020100700050769020b0e00700050d03020968007
  | 7, 0, 7 => 0x17050d5e020964700170302090b3f13700050d0201480e007000d036609011300700050d03020974007005a050d030f090070073050703020b0070072050d0302090070017050d030209397005c17050d57020970005030271093f00700175a0d0302095970005070d5e026400700490d030209164b7007017050d030209700050d6f020901007
  | 7, 0, 8 => 0x50d03027d0900700050d7c020900567001c077b03020b0070005077a03020b0070017050a0d030209700050d0302790900700050d02090b78007001c0507020b0e007000d030209621300700050d0209770e00700050d7603020900700050d5e4602090070017250d0302091370017050d0302510b7005c170d03020913700050d030209752d7
  | 7, 0, 9 => 0x50d6f020980007000d66090b0e13007000d0302097f130070017050d03020148700050302483f002d7000d03020913004170005070d03027700700050d03026a482d700050d03022f09007000503350209002d70005070d02010e0070005183502090b40700072a03020b1300700050d03097e002d70017050d03020b12700050d180209402d7
  | 7, 0, 10 => 0x50d0302090b1070017050d03020977700320d6c02093b0070005430d02090e0070005070331020b007000d03027109130070005251903020900700052e0d03020b0070005250d0302380070017050d0209010e7000502090e3f002d70005070d03028200700050302380b3f00700050d0302810900700050d02096a0e2d700050d03090b7e007
  | 7, 0, 11 => 0x543070d03021070005070d03026a2d700050d030f48002d700320d3102090b00700070d03660b13007005c050d02090e00700050d030209850070005070d03028400700050d1803020934700050302093f003470005830d030209007000005070a0302006005c050d03024800700171c050703020b700050d0302096a3470005070d6f020b007
  | 7, 0, 12 => 0x17050d020b480e700170d0366090b13700050d030209008c700050d030209082d700050d030f0b480070005230d03020900700050302090b8b00700050d0302098a00700050d03020900107000d0302090b894b700050d0302880900700050d02090e8700700050d0f090e002d700050d0302860b007001705070d03020170017050d6f02090b7
  | 7, 0, 13 => 0x50d038f090b007001c490703020b0070005070d030f002d7000d03024813002d700050d0302480056700050d0355090034700050d036609010070005360d03020900700050d1802096240700050d8e03090b007001705430d0302097001b050d030f09007005c05070d030200700050d0f090b0e0070017050302093f2d7000d038d090b13007
  | 7, 0, 14 => 0x5960d03020b08700050d02090b950070005070d030f0b0070005072a0302002d70094050d03021500700050d1802090b9370092050d0302090070005250d910209007005c17050d0302097000d02090e13002d70005070a03020900700050d02090e0056700050d1102090b0070005030209163f0070005033502096200700050d03020b90007
  | 7, 0, 15 => 0x5070d03020056700050d3302090b00700050d039902092d70049250d0302094b70097050d02090e0070098050d1802090b7005a030209593f00700490302090b3f4b7000543070d110200700320d6c0209002d7000d03020913003470097050d03024800700030237093f130070017050d030f092d7001705070d020b0e70005070d52020b007
  | 7, 1, 0 => 0x179c050d030209700050d66090b0e00700055e0209643f00700050d02093b0e00700050d03029b090070061070d03020b00700050d0302371200700050d0215090e0070005060d03020900700050d7c02090b007003a0d030209130070017050d030f090b700070d030213002d700050d03023b4800732050d0302090034800059a0302090b007
  | 7, 1, 1 => 0x5070d03021500700050d1802090140700050d03a10209007009705070d030200700170d030209132d700050d03a0090b0070017050d5702090b70005250d0302510070017050d0302095670005430d03021200700050d030209009f700059e0d0302094170005250d03420900700050302510b3f0071c0507033d020b00800050703020b9d007
  | 7, 1, 2 => 0x17050d03021509700050d0329020b00700050d03020900a570005030201483f00700050d1802090ba470005070d03026e0070005257a03020900700a37b0d03020b007009717050d0302097001c05070302370070005072a03020b08700050d030209a2007000503350209010070005070d03660b0070005070d03023b007000d0302091613007
  | 7, 1, 3 => 0x7217050d03020970000050d03020910600050d18020b4840700050d031a09002d73205070d3d020b00800050d038d090b0070005030209773f00700050d030238002d7000d03a6090b13007000d03020939130070017050d0366090b70017050d0302093b700050209010e3f00700050a0d030f09007001c054307030200700050d02094c0e007
  | 7, 1, 4 => 0x50d02090babaa70005020b480e3f0070017050d760302097000366090b3f130070005a90d03020900700050d0302a809007000d03020959a7007000a0d0302091300700053502090b0e0070005250d6f02090070005072a03027f00700056f02090b3f0070005070d03024c00700050335020b4800700052a03020b12007000d5e02096413007
  | 7, 1, 5 => 0xd03020148130070005b20d030209007000d03b1090b130070005070d18020b40700b0050daf02090b70005070d02370e00700050dae02090b0070005190d1802090b700050d0302ad093470005ac0703020b007001705030209013f70005250d02480e00700250d036609130070017050d0302094c7000d03020b121300700050302096a3f2d7
  | 7, 1, 6 => 0x1c0703020b130070017050d0302092d70005072a030201007000d030209771300700050703020bb600700050d0302717700700050d030209b50070017050d0237090e700050d030209b400700050d030f37090070005070d03020b10700050d53030209007000d0209010e13007005c050302093f007000543070d020e00700b3050d030209007
  | 7, 1, 7 => 0x5030f090b3f0070005070d03020010700050d9102090b007001705250d030248700050d03ba090b00700050d030209b9007005c17050d030248700170503020b483f700050d035b090b0070005b80a03020900700320d6c02090100700050d7c020901007001705033502090b700050d035537090070005b7070d03020070005030f093f002d7
  | 7, 1, 8 => 0x70050d03020900700050d0302091e007000d0302096a132d700490d0302090bbb7000d020b480e1300700050d0209620e007001705250d02090e70005250d030f09007001705070d03023770005070d0302082d7005c17050d02090e7000523070d030200700050d0302624800700170502090b0e3f700490d0302094b2d700070d03020113007
  | 7, 1, 9 => 0x50d03020bbc0070005070d11020b00700050d182002090b70005033502510b0070005072a020b0e00700050d1f02090b00700050d030251002d700430d0302091300700050d03a6090b007005c050d57020900700050d1802510b40700170d03020901137000302093f13002d70005070d8e030b00700050302093f0056700170543070d03027
  | 7, 1, 10 => 0xd030f0913002d700070d020b0e13007000d6c02090bbf0070005076903020b00700050d030212002d70097050302093f00700050d02097f0e00700050d02090e0041700050d0302be090070005070d030262007005c0d0302091300700050d0342090b00700050d030209bd007005c1705070d0302700050d03027f4800700050d03024800417
  | 7, 1, 11 => 0x50d020964c500700c40d02090bc300700170d02090b0e137000d030f090b130070032070d6c020b00700050d0302380100700050d0302c2090070005250d03660900700170d03020b481370017050d03020962700050366090b3f00700050302093b3f0070005070d33020b0070005030215093f00700050d0271090e00700c1c00d030209007
  | 7, 1, 12 => 0x17050d03027109700050dca025d090070017070d03020b1370005240d03020900700050d6f0209002d700050d030209c90070017050d0302097f70017050d03020941700050d0209c8c7007000d03020913005670017320d6c02090b700050d030f15090070005070d03027100700050d03c6090b007001c05070302002d7001705072a03020b7
  | 7, 1, 13 => 0x970d03020913007005c050d0302092d700050d02480e002d7000d03660913002d700050d6b0302150070005070d03025400700050d1802370940700050d0302516200700050d0302098200700cdcc0d0302090b700050302094c3f00700050d030209cb007
  | 8, 0, 0 => 0x5250d030209010080000050d0302096a2d700050d0302d0090b0080000050d020b480e00700000d0366090b1300700050302090b013f00800050d0302375d0900800320d0302090b1300800050d0302090b00cf800050d0302090b1200800052a0d030209002d80094050d03020901008000005070d03020100700050d1802090b640080000050d6f02090b0070005ce0d0302090b008
  | 8, 0, 1 => 0xd2050d0302090b00800320d036c02090b00800050d0302090b9d00800050d0302370900348000d6b0302090b1300800d1050d0302090b00800050d0302096a0100800c105250d03020900800050d5e030237090080032050d0302093b008000005430d030209007004905070d03020b008005a0d0302090b13008000017050d0302090170000050302093f002d7000d0302090b0e13008
  | 8, 0, 2 => 0x50d030258094c00800055e0302090b3f0080000050d030f09002d7000005070d020b0e00700050d0302090b00bb80005b80d1802090b00800050d0302090b006d8001749050d0302090b800050d0302090b750080049050d0302091600800005c050d030209007001c05070302090b00800050d180302090100800050d030209004b2d800053e0d0302090b00800050d0237090b0e008
  | 8, 0, 3 => 0x17050d02090b0e70000050d030f090b0070005250d02090b0e00800050d03af02090b008001c050d030237090080005070d0302370b00800050d1802090b00408000017050d03020b48700050d03020901005680005250d03020b480080005250d5e0302090080005070d0302090100800050d0302090b00d3800050d0302090ba7008000525c00d0302090080094050d02090b0e008
  | 8, 0, 4 => 0x50302090b593f00800000d03020913002d700050d1802090b0e0080000050d030209005670017050d030237090b800050d03025809002d800050d02096a0b0e008001705cc0d0302090b8009405070d03020b008000d0302090b011300800050d1803020b48008000543070d03020b00800050d0302090bab0080005b80d030209002d80032050d1802090b00800050d03026a0b48008
  | 8, 0, 5 => 0x5070d03026a0b0080005250d034602090080005070d02090b0e00800050d03d602090b0080032050d030209002d8001794050d0302090b800050d6b1802090b00800cd050d0302090b00800001705070d03020b70005250d030209590080005470d0302090b00800d517050d0302090b800059e0d0302090b008000d0302090b13d400800050d0302ad090b00800050d03020900402d8
  | 8, 0, 6 => 0x50dca0302090b00800050d0302090b000880000050d0366090b0070000050d0302093b00700050d0302090bd70080000050d03021509007000d5e0302090b13008005a050d030209002d80005070d1803020b00800050d0302090e002d8001705250d0302090b800050d0302090113008005c17050d0302090b800052a0d0302097f0080017050d03023709008000097050d030209007
  | 8, 0, 7 => 0x1705070d0302090b800d9050d0302090b0080094490d0302090b00800050d0302090b0041800050d036c02090100800d8050d0302090b00800050d0302090b89008001705250d0302090080005250d03020939008005c17050d0302090080017050d180302090b800050d0302090b00aa80017050302090b3f0080017050d0302096a0b80005ac0d0302090b00800050d6b030209002d8
  | 8, 0, 8 => 0x50d03020901004b800050d0302090b0093800050d02090b0ec700800050d02db090b0e00800050d030237097700800050d180302510b00800050d039902090b008000005030209013f00700da050d0302090b0080000050d0302094c0070049050d0302370900800050d02090b0e13008001c0d0302090b1300800b0050d0302090b00800052a0d0302090100800050d0302090bb6008
  | 8, 0, 9 => 0x17050d0302090b13800a3050d0302090b00800c1050d0302090b00800052a0d02090b0e0080098050d0302090b00800170d0302090b1300800050d0302090bdc00800050d02090b0ec3008004905250d0302090080000050d1802090b4070000050d0237090e00700052a0d03020b480080005070d033d020b00800050d6c02090b0e0080049050302090b3f0080005070d03020b13008
  | 8, 0, 10 => 0x50d02090b0e002d800050d0302090bdf008000d0302090b1300de80005430d030237090080005070d036c020b00800050d030209dd0b00800000502090b0e3f00700050d03020b64480080005690d0302090b00800050d5e03020964008000005250d0302480070005070d03020b1200800050d03020b48002d800050d5e030209002d800000503020b483f00700050d03025d090b008
  | 8, 0, 11 => 0x17050d036c02090b80005250d0302370900800000d030209011300700e2050d0302090b00800050d0302090b0034800050d02090b0e004b800050d0302090be100800000543070d03020070005030237090b3f00800050d030258090100800050de00302090b00800050d02090b640e008001b050d030209002d8000005250d02090e0070005b80d03020901008000005070d030237007
  | 8, 0, 12 => 0x50d0302090b00a480005070d03020b64008009405250d03020900800050de40302090b00800050d030237096a00800050d03e302090b008001c050d030209002d80032050d030209010080005070d03020b002d8000543250d0302090080017052a0d0302090b80094050302090b3f00800053e070d03020b008000017050d030237097001b050d0302090b00800050d0302090100408
  | 8, 0, 13 => 0x17050d0302090b6480005b80d02090b0e00800001705250d03020970017050d0302090b2d800005c17050d030209700050d0302090bc5008000017050302090b3f7005a050d0302090100800d217050d0302090b800050d030209010e0080005070d03020b004b80005b80d03020b4800800e5050d0302090b00800050d180302370900800490d0302090b1300800050d02090bab0e008
  | 8, 0, 14 => 0x5960d0302090b0080032050d03020b48008000543070d0302090080005250d1803020900800050d02090b0e0040800000d02090b0e130070005180302090b3f0080017050d0302090b4b80005250d0302096a00800050d0258090b0e00800050d034602090b00800050d03020b480040800050302096a0b3f00800000d03020b481300700050d6b030209010080000050d03020962007
  | 8, 0, 15 => 0x50d0302090b390080005070d0302580b008005a050d03020b480080005440d0302090b0080000050d0302097f0070000050d0302090041700050d03020b480e0080000320d6c02090b007000d030237090b130080032050d02090b0e0080017050d03af02090b80017050d030209002d8000005072a03020b007001c320d0302090b00800e6050d0302090b00800050d6f0302090b008
  | 8, 1, 0 => 0xe9050d0302090b00800050d6b02090b0e00800050de8030209002d800c4050d0302090b00800050d0302090be700800050d030209c80b00800050a0d030209002d8001705b80d0302090b800050d03024f090b0080005070d03020b004080000050d0302710900700050d02090b0e00aa8005a050d02090b0e0080005190d0302090b0080000070d03020b1300700050d0302090bbf008
  | 8, 1, 1 => 0x1732050d0302090b8000d0302096a0b13008005a05070d03020b00800050de80302090b0080005070d03020b0e00800050a0d0302090b0080005070d03020b000880017050d0302090b4080000170d0302090b13700050dea0302090b00800050d0302090b00de800490d0302090b004b800250d0302090b130080017050d030258090b800cd17050d0302090b8003205070d03020b008
  | 8, 1, 2 => 0x50d02090b010e0080000050d030248002d700050d0302090b6500800070d0302090b130080005250d030209130080017050d0302090b5f800050d03020b014800800050d5e0302090100800175a050d0302090b80017050d0302090b0e800050302090b3f1300800050d0302090beb0080005070d6b03020b0080049050d030209002d8000d180302090b130080005072a0302090b008
  | 8, 1, 3 => 0x50d03023709640080000050d0302090034700050d03023709002d80005250d036c0209008000005030237093f0070005036c02090b3f00800050d032002090b00800d1050d0302370900800050ded0302090b00800b017050d0302090b83205070d0302090b0090000050d02090e002d700050d0302090b7700800052a0d0302370900800050d0302090bec0080017050d6b0302090b8
  | 8, 1, 4 => 0x5250d030209002d8000d0302090b13ee0080005430d0302090b00800d5050d0302090b0080017050d0302090b01800050302090b3f002d800a305070d03020b00800050d5e02090b0e0080094050d030209002d80000053a0d030209007000005070d0302002d700050d5e03020b48008001c050d030209010080005690d02090b0e0080005070d03020b0100800052a0d180302090b8
  | 8, 1, 5 => 0x50d18030209002d80017050d030209010080005b80d0302370900800050d0302ad37090080000050d03020916007001c050d03020b480080005070d5e03020b00800050d030209ef0b00800050d0302096a002d8005c050d0302090b0080005250d030209004b800050302090b3f004b80005250d03020964008000017050d0302092d70073050d0302090b00800050302090b643f008
  | 8, 1, 6 => 0x59e250d0302090080032050d030237090080000050d03020939007002a0d0302090b1300800005a0d030209590070000490d0302090b4b70005070d030209002d800050d03023709004080017050d5e0302090b800000d030237091300700050d030209f00b00800050d03020901e700800057a0d0302090b008000518033502090b008001c050d02090b0e00800050d02090b590e008
  | 8, 1, 7 => 0x250d030209130070005077b0d03020b008005a050d03023709008000d0302090b13002d800050d180302090b40800050d030237090e0080017050d03020b4800800050302090b3f0040800050d0302090b005680005250d030258090080000050d5e02096400700000302090b3f1300700050dca030237090080005030258090b3f0080005070d03020b59008000547250d030209008
  | 8, 1, 8 => 0x50302090b0e3f00800c4050d02090b0e0080000050d03020b1200700050d0209c80b0e0080049050d0302090100800050d03021509002d8003205250d030209008000596070d03020b0080000050a0d03020900700171c050d0302090b80017050d0302090b5980032050302090b3f0080017050d02090b0e008000d0302090b64130080005250d0302090040800050d033102090b008
  | 8, 1, 9 => 0x5f20d0302090b0080005250d030209004180049050d0302380b0080000050d0209010e00700050d03020901f10080005250d6b03020900800050d180302096200800056b0302090b3f0080000050d03020148007001705070d03020b00800050d03020913002d800050d030215090b008005a05250d0302090080005250d0302090e0080005070d03020b4d008005a050302090b3f008
  | 8, 1, 10 => 0x50d0302db090b008000d0302090b13004080049050d02090b0e00800050d036c0209002d800f3050d0302090b008000d030258090b13008001c490d0302090b00800050d03023709010080049050d03020b4800800001c050703020b00700050d033d02090b0080000050d0302097700700b80d0302090b1300800050d0302090bee008
  | 9, 0, 0 => 0x50d6b0302090b0085a050d0302090b008050d0302090b0e00832050d0302090b008050d0302090b00408000d0302090b13007050d030258090b00805b80d0302090b008050d0302090b004b8050d0302090b640080005250d030209007050d0302090b002d800050302090b3f007052a0d0302090b00800050d03023709007050d036c02090b008
  | 9, 0, 1 => 0x50d0302096a0b0080017050d0302090b705250d0302090b00894050d0302090b0080005070d03020b007050d030237090b00800050d02090b0e00700050d03020b4800749050d0302090b00800050d0302090100717050d0302090b0081c050d0302090b008050d0302090b59008050d5e0302090b00800050d030209002d7050d0302090b01008
  | 9, 0, 2 => 0x50d0302090b1300805070d0302090b008050d180302090b008
  | 10, 0, 0 => 0x50d0302090b007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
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
  | 0, 0 => 0xfff01f8ffffffc1f8f3fffe1c3fff0000fffff0000000ff00000fffffff0000000000000000000fff01f8fffff0000000f0fe000000fe0000000fffff0000f1fc00000000fff00ffe00fcfffe1c31c70e391c7331c63935fffffff0000000000000000000
  | 0, 1 => 0xf1ffc0000000fff00ffe00fc0f01ffffff01fffffff00000ff0000000fff0000fffff0000000f001fff000fe00fffff00000ff0001e3ce38f1c6e38cce39c6ca0001e3cfff0000fffff00000000000000fc001f8fc0f0fc1f8f300000000000000000000000000
  | 0, 2 => 0xfffffffffffffffffff0001e3ce38f1c60000000000000001e3cfc001f8fc0f0fc1f8f30f001c31c7f0391c733e39c63500fffff0000000fffffffffffffffffff000fe070000003e070c0000000000f00000000ff9fe000001e3c0000000000000000000
  | 0, 3 => 0xf0fe000000fe00000000000000fffe1c3000ffff00000fffffff0f01fff000fe0000000fffff00ff00000ffffffffffff0000000ff01e3cfffffff00000000000000000000000000000000000000f0fe000fff0000fffff0000000fffffff000fe0000000fffff00
  | 0, 4 => 0x1e3c1c70e391c7331c639350001e3cffff1c6fffff00000000001e3cffff1c6fffffe39c6ca0001e3cfff0000fffff00000000001e3cfff01f8ffffffc1f8f3fffe1c3fffffffffffffffffff00fe1c3e38f1c61c7331c63935f0fe0000000000000000000000
  | 0, 5 => 0x1e3cff80000ff8fc00000000000000fff01f80000000000000001e3c0000000000000000000f0fe000fff01fffffff00000ff0001e3cffff006fffff0380608ffffffffff0000fffff00000000000000000000000000fc1f80000f1ffc0000000fff00ffe00fc
  | 0, 6 => 0x1e3cff8f1feff8fcff9fefbfffe1c3fff0e01fffff0060104000000000000000000000000000001e3c0000000000000000000f0fe000000fe0000000fffff00fffe000fffffff00000fffff00f000000000fe00000000000000ff000000000000ffffffffffff
  | 0, 7 => 0xfffffff000ffff00000ffffffff0fe000ffffff8fffffffffff30000000000000000000fc1f8000001e3cffff1fee38cce39c6ca0000000e38f1c600000e39c600fffe1c3fff0e39fffff1c63935fffe1c30000e39000001c639350000000fc001f8000000000000
  | 0, 8 => 0xf0ffe3cfffffc6ffffffffffca0000000000f00000000e39c6000000000fc001f8ffffffffffff0000000ffff1c6fffff00000000001e3cffff1fefffffff9fefb00f1ffc0000000fff00ffe00fc0001e3c0000000000000000000f0fe0000000000000000000000
  | 0, 9 => 0xf0fe000fc001f8fc0f0fc1f8f30001e3c000f00000000ff9fe000000000e3801c0e38cce01c0c20001e3ce0001c0e00c0e01c0c2ff000000000000000000000000fffe1c3fc00ff9fc0f0fc7f9f7ffffffffffffff000000000000fffffff03ffe0703f0f03e070c
  | 0, 10 => 0xfe0000000fffff00fffe1c3000000000000000000000f1ffc0000000fff00ffe00fc0001e3c000f0060000003806080001e3ce38f1c6e38ccff9fecaf0fe000000000000000fc1f8000000000000000000000fc1f800fffe1c30000000000000000000
  | 0, 11 => 0xe38f1c6e38cce39c6caf0ffe3ce38ffc6e38ccfffffca0000000000f00000000ff9fe000001e3cfffffffffffffffffff00f1fc00000000fff00ffe00fcff01e3cfffffffe38cce39c6ca0000000e38f1c6000000000000ffffffffc001f8fc0f0fc1f8f3
  | 0, 12 => 0xfffe0001c70e39000001c6390000fffff0000000ffffffffffff0000000fff01fffffff00000ff0000000000f00000000e39c6000000000ffff1c600000e39c6000001e3c000f00000000e39c600ff00000fffffff0000000000000000000ffff1c6fffffe39c600
  | 0, 13 => 0xfffe000000fe0000000fffff00fffe1c30000e01000000060104f0fe0000000000000000000000f000000000fe00000000000000f0fe000fc0fff8fc0f0ffffff3fffffffe38f1c6e38cce39c6ca0f01ffffff01fffffff00000fffffe1c30000e00000001c63900
  | 0, 14 => 0xfffe1c30070e010070300601040001e3ce38ffc6e38ccfffffca00000001c70e391c7331c639350001e3cffff1fffffffe39c6fffffffffffffffffffff00000000001e3cffffffffffffffffffffffe1c3fc70ff9fc7f3fc7f9f70001e3cfffffffffffffffffff
  | 0, 15 => 0x1e3ce380000e38cc0000000ff0e003fffffff000ff001ff030001e3cff8f1fefc0f0fc1f8f3fffe1c3000fe0000000fffff000000000fff01f8000000000000ff00000fff0000fffff00000000000000ff8f1fefc0f0ff9fef30001ffffff01fffffff00000ff
  | 1, 0 => 0x1e3ce3801c6e38cc00000ca0000000fff01ffffffffc1f8fffffe1c31c000381c0301c038310001e3ce3801c0e38cce01c0c20001e3cfff01c0fffffe01c0c20001e3ce38f1c6e38cce39c6ca0000000ff8f1fe00000ff9fe000000000000f00000000e39c600
  | 1, 1 => 0xf1fff0000000fffffffe00ff00f1fc00000000fff00ffff8fc00fffff0000000fff00ffe00fcfffe1c30000000000000000000fffffff000fe0000000fffff000001e3ce38ffffe38ccfffffff00000000000000ffffffffffff0001e3cfc001f8fc0f0fc1f8f3
  | 1, 2 => 0xfffe1c3fffffffffffffffffffffffffffff01f8ffffffc1f8f3ff01ffffff01fffffff00000ffff00000ffffffffc0f0fc1f8f3fffe0000000000000000000000fffe1c3ffffffffffffffffffff000000000fe0000000e39c600fffffff000fe000000003e0700
  | 1, 3 => 0xfffe1c30000000000000000000fffffffffff1c6fffffe39c6ca0000000000ffff00000fffffff0001e3cfffffffe38cce39c6ca0001e3cff8f1fe0000000000000000000fff01fffffff00000fffffffff000fe000000000000000f01ffffffffffffffffffffff
  | 1, 4 => 0xfe1c300000001c7331c6393500fffc00000000fff00ffffffcfffe1c30000000000000000000f0fe0000000000000000000000ff00000fffffffffffffc1f8f3fffe1c303ffe0703f0f03e070c0001e3c000f00000000e39c60000fffff0000000fff00fffffff
  | 1, 5 => 0xfe0000000fffff00fffe000000fe0000000fffff00fffffffff8f1feff8fcff9fefbf000000ffffe00fffff0000000ffffffffff01fffffff00000ff0f01fff00000000000000000000001e3cffff1c60000000000000001e3cff801f8ff8fcfc1f8f3
  | 1, 6 => 0xfffe1c3fff0ff9ffffffc7f9f700fffff000000000000fffffff0001e3cfc001c0fc0f0e01c0c20001e3ce3fffc7e3fcfe3fc7cefffe1c3fffffffffffffffffff0001e3cffff000fffffe39c60000f1ffc0000000fffccfffc6fef0fe000fffffffffffffffffff
  | 1, 7 => 0x1fff0000000fffff00000ff0001e3cfc0f1f8fc0f0ff9fef30001e3ce38f1c6fffffffffffffffffff03ffe07000000000000ff00000000000000000000000000f1fc00000000fffffffffffffffe1c31c70e39000000000000f0fe000ffffe00ffffffffff00
  | 1, 8 => 0x1e3ce3801c6e38cc00000ca00fffc30000000fff33ffe39fd0f001c31c700391c7330000035ff01fffffffffffffff00000ff0f00000fff01ff000000000000fffe1c3fc001f8fc0f0fc1f8f3ff01e3cffffffffffffe39c6ca0000000ffff1c6000000000000
  | 1, 9 => 0xff01e3c00000000000000000000000000ffff000fffffe39c600ff00000fffffffffffffffffff0000000fffffff000000000000fffe1c31c700001c7330000000f0ffe3cff8fffeff8fcffffffb0001fffe38f1c6fffffe39c6ff0f01fffffff1fffffffe39c6ff
  | 1, 10 => 0xf0fe000000f00000000e39c600f0fe000000fe000000000000000000000fffffffffffffffffff0001e3c0000000e38cce39c6caf0ffe3c00000000000000000000000000fffffffffffffffffffff01e3cfffffffff8fcff9fefb0000000fc0f1f8fc0f0ff9fef3
  | 1, 11 => 0xf01fff00001ff0000000000ff00fffff0000000000000000000f0fe000000000000000fc1f800000000003ffe0703f0f03e070c0f01ffffff01ffffffffc1f8ffffffffffffffff00000fffff00ff00000fffffff00000e39c600fffe000ffffffffc0f0ffffff3
  | 1, 12 => 0xf0fe0000000e00000001c63900ffffffffffffffe38cce39c6caffffe3cfffffffe38ccfffffcafffffffe38ffc6e38ccfffffcaf000000000fe0000000e39c600fffe000fffffff0000000000000f01fff03f000703f0f000000cf001e3ce38ffc6e38cce39c6ca
  | 1, 13 => 0xff01e3ce38f1c6e38cce39c6ca00fe000000000000000fffff00f0fe000e38ffc600000fffff00fffffff000f00000000e39c600fffffffe38f1c6000000000000ffffffffc0fff8fc0f0ffffff3fffe000fffffffffffffffff00f0ffe3c000fe0000000fffff00
  | 1, 14 => 0xfffffffffffffffc0f0fc1f8f3fffffffffffe00ffffffffff00ff000001c70e39000000000000f0ffe3ce38f1c6e38cce39c6ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa6cad7fff5bf8ffffffcbfbf3eeec9d3fff4820fffff34a6b21ff81120fffffff49200494905caa6cad7fff5bf8ffffffcbfbf3f0fe408492fe9024955fffff0044f1fc0249244bfff00ffe00fceeec1c31c70e391c7331c63935fffffff9248124924aa92124a3
  | 0, 1 => 0x55f3ffca69a54ffff88fff04fe0f01bf7b6d016fdb6aa00000ff8848892fff4800fffff24a4b00f080ad7492fe90924aa49490a31113e3ce38f1c6e38cce39c6ca995bebefffc904fffffa6b4f822224245fc013f8fc0f0fc1f8f3aa6cad79240120924aa90120a3
  | 0, 2 => 0x6db7edb6db556dedb5c1113e3ce38f1c6c3088c3184ca3337e7dfe093fcfe0f8fe1fcf31e125cb555f0a938e66e39c635007eedf0000000b6dffb6b6fa35593528000a40700000034040cb07e408492fa9024955ffbff00bb7feff9248124924aa92124a3
  | 0, 3 => 0xf0fe408492fe9024955fffff0066a414100036fb00000594b07d0f01bf7db67fb4b6dff6dedba3ffc99b2ffffffffffff6dedb5cff93f3cfffffffcb288cb594de5581120a69a54f49200494005cf8fec9afffc800fffffb6b6f00fffffffdb6ffb4b6dfffffffa3
  | 0, 4 => 0x1113e3c8e38f1d8e3998e71d96995bebeffff9c6fffffe7bcfca995bebeffff9c6fffffe7bcfcabb7fefffffc924fffffb6b6fa3bb7fefffffdbfcffffffebfff344801006db7edb6db556dedb5c116d0e3e38f1c655533552a969f0fe408492c80024955b6b6f00
  | 0, 5 => 0x3337e7dff8c124ff8fcb696ea3aa6cad7fff5bf8db6aad81b0f31113e3c8208104820888210482f0fe408249804b49200921245c995bcbafffe806fffff27a4f08ffffffffffc924fffffb6b6fa3aa6cad7db65bb0b6dfffcbfba3fffffffb6da56ffffaafff24ff
  | 0, 6 => 0x3337e7dff8f3feff8fcff9fefbccc8992fff4c01fffff24e4b048848892db64800b6dff24a4b003337e7d9208124920a892124a3fafeedfdb6ffb0b6dfffffffa3ffff528fffffff6db55fffff5cf0c8000492fe90249556dedb00ff8112092481242495524a4b00
  | 0, 7 => 0x77b776d000b7ff00000db5b4fffafeedfffffff8fffffffffff3a06c0004925a9024955fcbfb00bb13e3cffffbfeebacceb9d6da1113428e38f1c661844e39c648eeec9d3fff4e39fffff3ce7b3566a414100006390000018430352224245fc013f8d80a0d81b0f3
  | 0, 8 => 0xf9ffebefffffd6ffffffffffca905a408492f88024955e7bcf002224245fc013f8fc9f5fcbfbf399498b2ffff9c6fffff65acb48bb7feffffffbfefffffffbfffbddfbffeb6da54ffffaafff04fe995bebe9248104924aa8210482f0fe4080008000000009212400
  | 0, 9 => 0xf2fe64dfc093f8fc0f0fe1fcf33337e7ddb0f3b4b68fcff9fea30000a14e3851c0e38cce09c2c21113e3ce2091c4e20c8e21c4c2ff81120924812400000000000066a4345fc017f9fc0f0fc5f8f7ffffffffffffffdb6aadb5b4ffdddbdba03fec0703f0f03e070c
  | 0, 10 => 0x1012408492fe9024955effdf00eeec1c3104002010422100202177f7ffdb69a56ffffa8fff24ff1113428000a006000000300408b17fe3cebafbd6e79ddffbffcaf0fe408492da9024955febff002224245d8013b0b40f0fc1f8a3eeec3c79040120904a290120a3
  | 0, 11 => 0x61870c261844618c248f1ffe3cebaffd6e79ddfffffca3036408490f29024854ff9fe001113e3cefbffdfefbddeffdfdeeefdfd7b6d256bfffaafff20ffff93f3cfffffffebaccebdd6de1101020e38f1c6410004108048ffffffffe493fcfe4fafe1fcf3
  | 0, 12 => 0xeeec1001c70e390c3111c6391444fffdf249244bffffffff6fff0000000249004b49200000005c1012408410f08020844e39c600995b428ffff9c66db55e7bcf481113e3cc30f184a28cce39c682ffedbf7fffffffdb6aad95b0ff995bcbaffff9c6fffffe7bcf48
  | 0, 13 => 0xffff528db6ffb424955fffff0044801000000401000000040004f2fe64d9008120900a092124a3f080000492fe90000004949000f2fe64dfd2fff8fc9f5ffffff3ffffffff3cf1e6f3ceef39e6eb8f49bf7fff496ffffff24a4bffeeec1c31860e30145331c63921
  | 0, 14 => 0xccc81820070c010070300601041113e3cebaffd6e79ddeffdfca00000000c30e190c3110c619141113e3ce79f1cfebacce39c6deffffffffffffffffffffffffff995bebefffffdffffffeffdfdeeeec3c7fc71ff9fc7f3fc7f9f73337e7dffbffffffbfdfffffff
  | 0, 15 => 0x1113e3ce38c104e38cca294682aa0c0035965ab000077000fb013337e7dff8f3feff0f8ff1fcfbfefe5cb596feb034d77fffff21aa00000fff5bf8492004809050ffc99b2fffc924fffff24a4b00333766dff8f3fefd8f4ff9fefb0000ad7249004bdb6aa00000ff
  | 1, 0 => 0x1113e3ca288146c308882104ca2224245fc913fbfd2f0fc1f8ffeeec1c31c402381c4321c038311113e3ce38d1c4e38cce29c6c2995bebefffd9c4fffffe6bcfc2bb7fefff3cf1e6f3ceef39e6eb3337428ff8f3fe6d854ff9fe581113428c30f18420844e39c600
  | 1, 1 => 0x44f1fd7249244bfffaaffe00ffe4fdfc06db7edbfff55ffffbfc44fffdf249244bfffaafff24ffccc8182004000000402000000077b776d000b7b400000db5b4a31113e3ce38f7dfe38ccebdd6de000000000000002495524a4b00bb7fefffe493fcfe4fafe1fcf3
  | 1, 2 => 0xeeec1c37df7efb7df777defb7dffffffffffdbfcffffffebfff3ff81bf7b6d816fdb6aa00000ffffa5365ffffffffd2f0fd5f8ffffff528924812400000921240066a41416db7efb6db557defb7df0da408492fe9024955effdf00dddbdba036ec0402d0f03e0700
  | 1, 3 => 0x66a41410000020000001002021fffffffffff9e6ffffff7befeb000000000036db00000494905c1113e3cefbffdfebaccebdd6de3337e7dff8f3fedb0a8db1b4fb8848892fff484bfffff24a4b5cfffffffdb6ffb4924aadb5b4a30f01bf7fff7ffffffff6dedbff
  | 1, 4 => 0x6c0c3000000014533142292144fffc8249244bfff55fff6ffceeec9d39240020924aa1002021f8fec9a9248000924aa9212400ffedbf7fffffffffffffdffbffccc818201f6c0301f0701e030c995bebedb6f984b6dffe7bcf8244f7fcd249244bfff00fff24ff
  | 1, 5 => 0x4927e90249556dedb00ffffdbadb6ffb4b6dfffffff00fffffffffcf3feffcfeff9fefbf8c8892ffffe90fffff6dedb00fffffffb6d816fdb6aa92124ff0f01bf79240124924aa00000a3995bebeffff9c6db6aac3184ca3337e7dff8d3fcff8fcfe9fef3
  | 1, 6 => 0xeeecbd7fff5ff9ffffffcffbf7003664d00000000000092124a3995bebefe491c4fe4fae61ccc21113e3ce3bfdc7e3bcde3fc7ceccc81826df7edb6df576dedb5c995bebeffff984fffffe7bcf8244f3fdc249244bfffccfff46fef0fe4086dbfedb6db55fffff5c
  | 1, 7 => 0xad70000000924aa00000a33337e7dff0f3fcfe8fcff9fef31113e3ce38f1c6e79dde7bcfcadddbdba03fec070360a034040cffc99b29248124924aa000000044f1fc0249244bfff55ffe4bfceeec1c31c70e39186221843035f8fec9affffe90ffffffffff00
  | 1, 8 => 0x101a34a280146c308800000ca44fdfc3249244bfff33ffe29fd0e001c31450029186220000035ff81bf7fffffffdb6aa49490ff0f01120b6d016f49200000005ceeec3c7fc413f8fc4f2fc1f8f3ffdbfbeffffffffffffeffdfde9901020ffff9c6492004108048
  | 1, 9 => 0xff93f3c9248124820888210482985ac9affff880fffffe7bcf00ff81120fffffff6db556dedb5c00000006db7edb49200494905ceeec1c31c708201c7331422921f3ffe7dffafffeff9fdffffffb1113effe38f1c6f3ceee39c6eb1f13ffff7df1effbeeee39c6ff
  | 1, 10 => 0xf0fe408410f08020844f39e600f0fe408492fe9000000db5b4008848892fff7edbfffff6dedb5c0012e1c0000000a28cca294682f1ffe3c82081048208892124822224245fdb7ffbfdbf5fdffbffffb7f7dfffffffffafcffdfeff323664dfd0f3f8fc8f4ff9fef3
  | 1, 11 => 0x701365000016f0000000000ff007eedf0000000924aa92124a3f0fe408480929024050fe1fc00000000001b6c0301b0501e030c2f25bf7fed13ffff6fafc1f8ffffffffffffffffffffffffffffff93528fffffff69a44ebdd65cffff76dffffffffdbf5fffffff
  | 1, 12 => 0xe0ec0000820e10041111c63900fffffffffffffffbeeefbdf6fffffff3cfffffffefbddfffffdeffffffffbefff6f7dfffffffebf092408492fe9020844ebdd600ffff528fffffff49200db5b45c0d019b202d00070360a000000cf193e3cebaffd6e38ccebdd6ca
  | 1, 13 => 0xff93f3cf3cf1e6e38cce39c6ca007e408000000024955b6b6f00f1ff428ebaffd665955fffff48fffffffd34f1a4b2ceef39e6a3ffffffff3cf1e6d34aad31a4ebfffffffff6fffcfedffffffff3ffffdbafffffffffffffffff5cf1ffe3ccb2ff94a69ddfffff82
  | 1, 14 => 0xffffffffffffffff6faff5fcffffffffffffffb4ffffffffffa3ee801001c70e39082000841014f1ffe3ce38f1c6e38ccf39e6ca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 244 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 244 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 244 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 244 then wireAt i else 0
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
  | 6 => 32
  | 7 => 531
  | 8 => 611
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbc25c7b1
  | 6, 0 => 0xfa21ddaceda89adadef904b9d795c9b4d6ae6d29cf8a878ccda520eeca4cd0a0c933699fb9130c80b357ee2bb2cd36c4a64b3b4f9a95262a96ac2d276e4065b26dd598346cd49e366b1a143a5896577c577be2e652db39274e254fde40fd50dd3cb854462c46adea1dbc816d1873d6980ff07bf00b7dd99c0ae6d7e504c3675c
  | 7, 0 => 0x1c71e4881b61b3471ab5e84e1aa9c63c1931313f1885cd5418780cfb185592fa17bf34b4166030cc162a77ff15dae8bf15bdb96715611b6714eea7e714cb53df1467593813ffcb9c13675ed813525e14134569fd130cb9c81297dbf8124b489e12344f22120d0f3e11a581a210c2f505106f59aa105fae6e103489f2101631ce0fa5fd120f6354fd0f00ef090e150fb00da73adf0cd582ae0c902a490c00dc9d0a5fd68b0a35e04f0975d7d209380fd4091783d608ff05a508b4f0a307b3f6a507afb533076ca8b50706b2c406b831c80650a42c060dadcc04bc7839049c212e02d6b59702c0323a02a5da070285c8da01c0a2e701701e9d01520e140072b2ac
  | 7, 1 => 0x389ff052384526e53804dfb937e6f41937246ae436fff84635d2ac59357a787a352db0c9347febe2346607f83407c4b833a2557d33153461330fd5ca32fc7c1030cc821c30be6335308a6b403056d5992f3605002e08965c2df7d7e62cf997152cc663a72c94ae572bf013192b6bd6b12b2191372b03cfe629689b072931c02929118cb728f0c9bc28e7344628abb55428a985ec28727a4427531fb926cf67d326bde4b6267858ab2634f4c42604191425fbf885251ff9a024d1ae5b2490f636248359c323f4142323daaaca236cd5f9234d7525233bb58922b3a1fa228d49a22277646122290fc920e5525020ae55401ff036351f5c86281db0efb71caf0186
  | 7, 2 => 0x59a76ea1588f44ed5821f3d656be6d8f5690d60d567d76b8556012295476faa35442c47552d7e4e852bede4351b27c0b5127d968511fbe8b511a28bf50059af34f794c924f3f54964edfaee24eddeff44ddd2f934dac8f334d849ff84cafc42b4c83a5fa4bbd02394bb054c54b93e3a44b0369744a6df7934a1c094b48a7e7ea480d3d3747c4005c47b4b44346a7880d45e9f25f452fd3f844ccbef144ae969642bf322f428bfec14238d4a8421dfd19420c42fc41c9edef41c196ce41a33217412ec8844128b8583f674cd43da1925e3d6d90453cc514323c58ab683b93fa653b8dcaae3b3596cf3aafa0d53a98b8af3a292a3239b5888339ac2e7f390150a3
  | 7, 3 => 0x764e4dc376186542759c7f737567283f7431651f73dba243731e70dd72ba791d72b66a12727c228272226be571d703ac70f88ce6709b34bc6fea429c6e379d406e295eb96e0b1dfc6de78ef06da735336c8448876c7d91a16c35f3ef6bdbbe3f6b7f01cc6b7c8a826b606f4e6b34f9f16af397156ac2dd036a96cf4869c6793a68c920746884795d67506bad663e1bf465a550f9654a8cf36522b22b6507beae64e7d4c564b2fce36412c20e63e0daa3639ff5ea62fb681962e3bf6261597ebe603392ad5fc198275fa4a91b5ec709475d557ca95d4d318a5d2738d75d02ad7d5c19f3645bc1c96e5bb897685bb265c85b32f1cc59f643b959df749a59b50b98
  | 7, 4 => 0x99dcb4f3993a630597826af99699d7ee96908a20939971f6927c3e889250f5f5923e8a8f91c74ca4911ba78c9113a2ba902524eb8ff1716e8f7116658f0c67508f0439188ef38f198eac1c1c8dde53a18d6196138d44168d8d0962348c9120fe8a6c67b389e0e4fd89b5f81089aaf21e89a81592885e3dac881bae0987e6404787bc9a84878ee184875bae1686edd945864f6fe9848f91948470c92783f258eb83b3d10982f8317e82649a208255a15a8159c9f080b0623380945194800163fe7f7740317f16c98d7edf79a77ebd748f7e95877f7e36f1407d78da657cf4007c7c06d0a07b4e07a07b4357b27b205a2c7a63a7a37a4dbe1a7923b56e787d4dbb
  | 7, 5 => 0xb3a760c3b398956eb3532f07b33107d2b2df2d80b2b73e45b2496974b1bad7c1b17be717b12d927fb12085a2b03607c1afbc099aafba7b93afae72acafa095e0af95d99eaf8447e9adf88a58adc0bf04ad5428b2ad3ce00bac9d4b7eac65e7a8ac5bd2c7ac262f19ab4a57d0ab3cbb5daa85986baa735ec5aa06d6bfa9ff5d3ea9e134e3a9de09e9a9873909a8e27163a890d603a76b286fa75d8bfca71f529ca640357ba5b70c88a541e7aea53e5d47a5034202a4b936b7a44775c2a1ff4b3ca1f7b27fa11191f4a0c698b2a0aa0458a05b11ed9f6208409dede79d9da4174a9d94ea5e9d8d93ed9d4acfdf9d1992669c8253ef9ad4509d9a9a9c9d9a552cae
  | 7, 6 => 0xd0e504acd0af28cfd0a00e0cd047da2dcfd87c68cfd71f6ece860bb7ce7c4248ce4da72fce143b7dcd55dc3ccd3d5fe9ccf611f9ccd5d24dcc3ff22ccc057ca9cb767168cb57ccf3c9f0a1b0c945605bc8894cafc87af868c87414b8c7dde41ec793c55ac620ae6ec56630fac47709d4c45d8fa7c45af3f8c41caaeec4009111c3f6020bc35dcae2c33fdbf7c10ff2eac1025677c07bc497c0659019c047c27ec00c683dbfed5b53bfcc71d9bef72578bea80c7dbe6838b1be31eb63bd343ab3bd0f724abcdbee33bbc3745abb1f6992bae5d9d9ba2d1138ba1050b3b8160f6db7ae08a2b777c4cfb7599c14b7103733b6ef3eafb655f301b51dcba2b471f2e3
  | 7, 7 => 0xf494a606f3c280c9f2ef5589f1ee5b8bf0361239ef4b7560ef35183bef102628eefdf988ee5d5774ee0f2c2aedde4b17ed861738ebc13645eab87239ea86bbddea43a18aea11b61de9f51c55e8b96856e5d3c32de56d3d5be441dd62e3d9d697e3bc0f17e2e25028e270f368e2269ec9e1f6455ae075f5ffe01c9ac7df9f142bdf2f56a6debad3e1de495e59de409382dda7b50cdd8dea65dd596074dd008157dc1e7956dbef145fdbe64988db8828b0db80ec10db620d20db126aabdaeafa2fdae8fa02da208f12d9ec8cf9d90dbaecd7b762f6d69e9c4fd62b2b33d57d0288d4fca1f7d4799032d46a395dd3e96be5d3cffe8dd3014440d1b788efd168923c
  | 7, 8 => 0xffd52061ff8e117afeda9194fed42663fd5d2f32fc5978d2fb7b65c8faa06856f9ff19d6f9d49f2af9946afaf981aa31f85763bff822de5cf7aedcd5f7610cd8f7410804f64e45d9f5fe56cc
  | 8, 0 => 0x188bc8eb1884162217beeb92168f19c115ecdf7b15d172871526407d143b447a13d5d671137f559c13741cbf136fccfe13172ba712afea6011f56dd811337061107bd7e20f3fa5900f0eb80d0f011b9a0e0eabe20dd52f760dcb36fc0d0d0f390cd5cba30c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b0609310abeb7b10a944c7d0a7c280e0a7b81a90a39349c0a2c156509d68ccf09b19a3509362f25090539cd08acfdab089092cb0833f08107db97c8079c07a006f85203068a0226060e483705dedabf053879fc048b09aa03b7b65303976f440207384501dbcf080151f42a01203cb5011ae94c00e490f200e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x3a5d6d8d39a40a08394fb8b4392c4c5d38e1339038b59803375cae6737599ab236b8da2f3674907336703f893670394336650291360b263135758c3a34fa3e953415ef493380ffa7326090e2321af59831e4c1ee30f8a7682ee480802eada9342e8161812e4d59812dc2dfc42dbc729b2d85324f2c76797b2c6d94d32c54b4db2c3f58a52b6edaf12b1fd4852a134ad9299e18fb292cd5a028c111d3281f543527b71d7426e82b0124ebbc02247c3e7f24582c842406283b2374e4992337f35b22a83ace210bef7d20d53b2f209f67772073dbac1f6c42e51e6c691a1c4f9d401bfa5e071b23c1681aea0a4d1ab270b81a69146e1a19358c19cec221194af0fa
  | 8, 2 => 0x548865cf53a138d5536d36bc53064a7252f4ce4052c743405259d3f652307e3351e8ca4850a5f51e4fd860234fb656414f67b15a4f47666b4f23b3f54db846f84d654bd94d1f0d0a4ceeee9e4c976bcf4c197ce34beff09349f6a9c14999d4f84982a83a488161e44881287348729a8748262bfc479eb2bf4732c7a146710d20460f732745f2116545c4a49d455186bb454ab35b451c491b44fac76444bce07c44a1f91243007ac442a96605426ce24241a5e610416b83fa41579f7d4127055140c7e70740bb7374404f1c0b404bf1993ff68f7c3f96d4a93f465bba3f3c68383ef803273e95daab3d6e44253d5b38783d4653de3d421e443c5a87423b256fed
  | 8, 3 => 0x6f3bee466ddf9bf86dd143dd6dbc6b376ce1db266ccea5ed6c7230226bdfc9916af684036aad1ab569a020e96990f2506905f1de68cac957687be4eb6845dcd767fd978d67887f6666849277661c891c65cf86ba6589e6d0650d018563e0daa36379968f63794d0762e4a82462c0d36d6256236e623d59bb61cbcfb861aab76f611f4c9560b4fdac5ffebdc45fe8db155faa0f485f09e6af5f0070025e7a70745e76f40d5e46c38d5d9313835d17af7e5d16d8ca5c2d31435c09abb45b104e755abc8ed05a9e160e5a04d7e259140b1a586cdc5d57b36da457a5d13157071c3856e8bb2356cab36256b3b5c6566fec9355ca6f1f5566f34b554b873754faa4b6
  | 8, 4 => 0x82f60cfb82b4986e8245fc6c81a0fddb811449ba80f8674380a4cea98080963d805cdfa17fd0a08c7f4e6f717ee8f9c37eb1fcf27e66cd0b7e439ce07e22d36f7df89e587dbe67387d8efbe07c5139427bf5a68f7be224367b4f81ea7b34b1e67b0410d47ae5581c7a7d51517a00961c79eed83c796de2c778bbf1df789c2ad6781bbe887703944876f5200b769239d8762e800a7610422375ae762f7583527675091c4474e40e3c748f851c744b2fc67433b9e773fcdb2e73f5bfea73ce2ab6737eae2a730253f47289c442726fb1a87238ba20723112c2716e180b712eded370c409cc709f29e0709007b36ffad12e6ff842d26fe334a96fdfd4706fdeeb23
  | 8, 5 => 0x9fdffdca9f9d36f59f665d639f586b5d9e87d3649e57715f9e2ebeaa9d99e6009d7dd3be9d74f3089d4346a79c702a6a9c5f7a039bab54569b53d3019af4a6149abe4f199a6fb15599e605dd99a889eb9980045f983b62c4980b978697c1956c971576b396d0746a95cf9faa95a5e40294ba15be948b205493ed392e92e0a5cc92b76c1d925af4c5924c0e4490bdf752904481bd902524eb8fd5b8278f50254b8f2bc7448e6174548e53f6198dbb17a38c564a1f8bfe1f158bf9ac1f8bd5dd3d8b0f80e88abc432d8a5c00318a31c075891d8b7387d44ae6878bfb7786ca8c49866762fa863e8dca8552cf1785096e75848e7339847d64f584515c628324efd2
  | 8, 6 => 0xbccc0212bcb08eaabca76cc7bc61b383bc493651bbe65413bb314856bb004d94ba7e2584ba1050b3b94a71c2b8c5c946b8a6039ab893fc46b7f3667ab7687b7fb6e81122b6c6f64cb55cf615b54ee1f2b5416367b4ca53c9b3a73663b2eae545b270e6dfb1c03c6db1969067b1835a13b0ba412eafe6373aaf29480eaedf1bd4aec60e88ae42d19aae0840e0adeac070ade48d5aadb40031ad2b887facade3f4ac88f15aac36fad4ac0707d9aba72f48ab2c30bbaa8f5ebaaa0ea173a9dcb0daa9950cc8a9167427a87d0737a81a4110a7da70eca7b45779a7451c10a6c36e48a570bcdca4c972f6a2dc573ea2856c09a250b03aa23a47c4a1227608a0580e3a
  | 8, 7 => 0xd76b586dd744e4e4d714b7dfd702bf77d6d9413cd56e1b5dd382f9b6d303e22ad2ffd68cd2ef3c3dd220727dd2093797d20732cdd1d1994cd1866965d0cad57cd0a04b2ccfb0dd63cfa4cb5dcf539ec1cee4c0d7ce88a557ce2f4783ce077de0cdfdc547cd087d4bccaea0ebcbf8a2e1cb4cccc0cb29cfb9cad798a1caa8a944ca247a61ca0f6bfbc88e04d1c7b2b977c74fc98cc749d4ecc665ab70c5abd254c550af1cc541960cc4fea445c31a71ffc30c1d85c2938dd3c2838668c2797b39c25b793ec24a4dcbc1c7c6d9c05ae385c01f313fbf932072bf45b7d7bf258e37bf203be4bf043721bed389eebe9151c1be46a967bd29a123bceb6dddbcd86f7e
  | 8, 8 => 0xf062e301f023cf4befa70086ef56e089ef463ff4eef0d408edc22ff3ed4cb68ced407379ed235708ec49cb77eb9a0147ea6b2033ea35130de9ece1f0e9c11186e9b0e5b2e955a311e7ab06f8e7484ecae6c9add1e6b6c017e682d354e6666fb2e646e807e6004226e5b9d19ce5b3348ae5443967e4fa4eb6e4c3df4fe45009ede3e7eb29e2a438f4e2699555e1f7d916e1daa23be11b01c6e04b7191dfdc66f4df7e4a35df632782df3590d5df333469df3041e7def13f23ded08536de2301cddd4e61d9dcdb46dbdc73032bdc63cb42db9cc1d4db22e5a3db194a79da67937eda3bba91d9ce1a0cd980a4dad962ace9d92f797bd8bf007fd8a178c2d8a058a1
  | 8, 9 => 0xff27f417ff26a433fe120a71fdcbb131fdae81a5fc481500fb8c9ad2fb7f6cb6fab63cc8fa8ae9a3fa15893bf8213c27f7fcf978f7e6f7f4f7e43a7df6d70d67f6b1a46cf65a6128f589f083f50052a3f4ea3e47f4d53b27f3e99500f3b5d1abf3481209f2d80fa1f2d2750bf29f9c74f2721ab8f1c13b9ff1585dc2f11ca230f110d2ecf0ca0198f08bbb4a
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47f1b3c92fdec9a6b6cd087d4bc2f82f95b2f317faac905a35aa179779a71f529ca31aba409222e77085e9baae6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe83f2081f1343d60ba2eaf1240227957f712859ef011f2fca40ebf39420c51f0e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x851c13150d400
  | 6, 0 => 0x650c1201001d4614c1300000163150d300000000000000200000650412020000065041202001093150d30000000000000010010d3140a3000000065041202001d4604c53000010d31402300000d9314143000001e3150d300000dd0510d30000000650c1201000143150d300001153150d30000000650c120100000650052020000046014200001d4614c1300001d4604c53000001a3150d30000000000000030000005101200001c13150d300000413150d3000000000000002000d9314143000000065005202000dd61115300
  | 7, 0 => 0x104c520000000000000020000000000002000000380a200000000000a101000004340220000000018c120000000000c1101000000000e10100000038062000000000000000000000001210100000000000040000000140102000000501620000000454162000000000041102000006011520000000000121000000006841200000001050120000000000141010000000000004000000000e1010000025494200000001040a20000000000c11010000000000001000000000e102000000000000500000000000050000036402200
  | 7, 1 => 0x500000068c120000000000000040000000041102000000000000000000104162000000000000004000000001410000000001401010000004802200000000000e102000003150d2000000000000004000000004110200000604c5200000000000000400000018c120000000305012000000000041102000006041620000000000000010000000000004000000000000200000000061020000000000004000000380220000000039012000000045514200000003040a200000000000000200000601152000000000000002
  | 7, 2 => 0x4140e200000000000000100000048062000000036414200000000000e1010000060095200000000000000400000000000040000000000003000004250820000000058c120000000000000030000000014101000006041620000000000c1101000000001210200000304122000000000000000000000381620000000000161010000000012101000004340a20000000204802000000000000004000000000e1010000003812200000000000000400000000000030000000014101000000190d20000000000021020000000002102
  | 7, 3 => 0x210200000000411020000000140101000000080a2000000000000003000000000000400000600d520000000650c120000000434022000000000002102000000001210200000018022000000042508200000000000e102000000000000400000000411020000000000001000000480e20000000314d52000000040412200000000000610200000000000030000000002101000000000a101000000480a20000000068c5200000000001610200000414c120000000000c110100000000c110100000000000000000000014102
  | 7, 4 => 0x21010000000000002000000190d20000000000000020000000014102000000000000000000314022000000026514200000000001610100000048162000000000000004000000000000400000000000020000000014102000000001210200000000c110100000454412000000000012101000000001210200000000121020000000012102000003150d200000000090920000000068412000000000140102000000001410200000164022000000000000001000000001210000000000000040000031412200000000590d200
  | 7, 5 => 0x20000000000000000000500a2000000000000003000006041620000000000121000000000000001000000000000500000050062000000000000001000000290920000000000000010000000000003000000000000100000000000010000043509200000000000000100000614c1200000000190920000000454c1200000000001410100000058022000000003814200000000000e101000004540e20000000000121000000000000002000004340a2000000005015200000000180a20000000068142000000000000001
  | 7, 6 => 0x141020000005909200000000000000200000000000040000036402200000003150d2000000000000005000003141420000000000021010000000000004000000580a2000000000000000000000000000100000000000020000000041102000000590d2000000001816200000000001410200000315092000000065041200000001040e2000000000000004000000000000400000000121020000006814200000000001610100000000c11010000005101200000003140a200000000000000200000000000000000000000004
  | 7, 7 => 0x6814200000000000e101000003150d200000006011520000000000000000000000000005000004141420000000000000040000000014101000001050d2000000000014102000000001410100000314162000000000014102000000000000100000650412020000000002102000000000000400000050162000000000014101000000001410100000000411020000005012200000000000000000000000000020000065002200000000000210200000454122000000000002101000000001410200000000c11010000000000001
  | 7, 8 => 0x14101000000000e101000000480e20000000000121010000000002102000000000e10200000464c52000000000000001000000000a101000000000000200000000161020000000041102000000000a101000000000610200000068c12000000000000004000004010120000000000000010000000000000000004551420000000000411020000000000000000000001410200000601092000000004841200000000000a101000001641420000000000000030000000000004000000000000100000000000030000000014102
  | 7, 9 => 0x61020000001802200000000000610200000000411020000045414200000000001410200000038022000000000000002000000000210100000068c5200000006005520000000000161010000000000002000000000a1010000000012102000003150d200000000000000100000000000050000000000004000003641420000000000141020000000000002000000001410200000000000040000000000004000000000000300000048c120000000000000010000000000004000000001410200000000000020000020480200
  | 7, 10 => 0x2651420000000000000030000000000002000000380a2000000000000004000000000610200000018c120000000000000000000000012101000000001610100000650c120100000000000020000003806200000000000210200000000000030000010509200000003150d20000000018022000000006841200000000090120000000000000030000000000002000000000a10100000254942000000000140101000001040a2000000000000004000000080a2000000043412200000001050d20000000000000050000000016102
  | 7, 11 => 0x40000001802200000001041620000000019012000000005802200000000381420000000000141010000000000004000000000210100000008122000000000016102000000501520000000604c520000000000021020000030509200000000180a200000000000000500000000000020000000000003000000000210200000039092000000000000002000000000e10200000000000050000000012102000004640a200000000000e102000003040a20000000464c120000000104c5200000000000a1010000031402200
  | 7, 12 => 0x31501200000000690d2000000060095200000000001610200000058c12000000000006102000003140a200000000000610200000000000020000060416200000000001610100000000000020000003816200000000001410100000000000040000000002102000000000000400000000000020000060416200000000000e10200000000000010000000005102000000000000100000414022000000000002101000000580a2000000000000004000004040a20000000000121020000000014101000000000610200000614c1200
  | 7, 13 => 0x16102000006500220000000600d520000000650c1200000000000000100000000c11010000000000002000004140a2000000000000005000000000a1010000000002102000000580a2000000000000004000000590120000000464412000000042412200000000001410000000314d52000000046414200000000580a2000000000014101000000000e1020000000000001000000510d200000000480a200000000000e10200000018162000000000000005000003140a200000000000e10200000000000010000000000004
  | 7, 14 => 0x2000000000000400000000c1101000000001610200000000161010000064416200000000581220000000000000030000000000004000000000e10100000000161020000045402200000000681420000000414c5200000000000000400000000000040000000000003000000001610200000000161020000000000002000000001410200000401012000000031416200000001640220000000601092000000031412200000000000000200000000000010000000041102000000000000400000000000000000004814200
  | 7, 15 => 0x121010000000000002000000500a200000004540a200000000510d2000000000000004000004550d20000000050062000000000000000000000000000500000454062000000000140102000000001410200000000000040000000000001000000000e10100000000000040000000000002000004649420000000611152000000000016102000000001410200000414162000000000016101000000000e1020000000000000000000000000400000601092000000000002101000001641420000000000161010000000000004
  | 7, 16 => 0x314142000000000000002000000000000100000454c5200000000000000100000000121020000000000000000000001210100000000000000000000014101000006504120000000000161020000000000005000001040e20000000038022000000005109200000000000210100000600552000000000000004
  | 8, 0 => 0x10000000000002000000000e100000000000210100000000141000000000000000000000000000500000000000050000000000005000000010510000000000000010000000000001000000000000000000000c51000000000014100000000000a101000000001410100000000000000000000000004000000001410000000000000000000000000002000000000000500000000000020000000041100000000000000500000000121010000000000000000000000000400000000021000000000002102000000000a100
  | 8, 1 => 0x9510000000000c1100000000000e100000000000e10200000000161000000000015100000000000000100000000121000000000000002000000010010000000000161010000000000001000000008110000000000061020000000000001000000000000100000000161000000000000001000000000000200000000c110000000000000040000000000001000000000000100000000c510000000000c11000000000016102000000004110000000000851000000000000001000000001210100000000000020000000014102
  | 8, 2 => 0x2000000000000200000000000030000000000002000000000000200000000121000000000041100000000000000200000000000010000000014100000000000000400000000c1101000000010d100000000010010000000000000020000000000001000000000000000000000c51000000000016100000000000a10100000000000030000000000005000000000000300000000161010000000002102000000000000000000000000040000000014100000000001210000000000c1100000000000e100000000000a100
  | 8, 3 => 0xc110000000000121020000000108100000000000210000000000161000000000000004000000001410100000000021010000000000000000000001210000000000c11000000000016101000000001610000000000000040000000041100000000000e1000000000016102000000000e1020000000002102000000000000200000000000020000000002100000000001410000000000061020000000002101000000000000100000000021000000000000001000000001410100000000000020000000016102
  | 8, 4 => 0x15100000000004110200000000141000000000000000000000000a1000000000114100000000000000000000000000040000000006102000000000000000000000c11000000000000002000000000000100000000061000000000000002000000000000100000000000040000000109100000000000e1000000000000001000000000000000000000141000000000000002000000000000200000000000040000000000000000000010110000000000000000000000000001000000000a10000000000000010000000012100
  | 8, 5 => 0x1410000000000000020000000000002000000000000400000001151000000000012100000000000000500000000c510000000000000020000000000004000000011510000000000021020000000041100000000000a100000000000210000000000d51000000000000002000000000a1010000000000001000000000e100000000004110000000000021000000000041100000000000000400000000021000000000108100000000000e10200000000000050000000016102000000000000300000000000010000000000001
  | 8, 6 => 0xe10100000000000040000000000005000000000a1000000000002100000000010910000000000121000000000000002000000000610000000000161020000000000004000000011410000000000c110000000000c510000000000061000000000016100000000000e10000000000c1101000000000000100000000801000000000002100000000000000200000000c11000000000000001000000008010000000000000020000000014100000000000000100000000000010000000000002000000000e1000000000000003
  | 8, 7 => 0xc5100000000010510000000000c91000000000000004000000000a10000000000c510000000000000020000000002100000000000000200000000c5100000000000000200000000000030000000000005000000000000200000000000040000000000001000000000000000000000000020000000041100000000000e1020000000041102000000000a1000000000016100000000000000000000000c1101000000000000000000000161010000000000004000000000a100000000000610200000000141000000000006100
  | 8, 8 => 0x161000000000101100000000001210100000000000010000000000004000000000a10000000000161000000000000004000000009410000000000000020000000000004000000000000100000000c110000000000121000000000000001000000000000400000000000020000000000002000000000000200000000c5100000000005510000000000061000000000002101000000000000200000000000020000000000001000000000000200000000000040000000012102000000000000000000000000010000000000000
  | 8, 9 => 0xc5100000000010d100000000000a10000000000411020000000101100000000000e1010000000000001000000000a100000000000000500000000121010000000000005000000010110000000000000010000000006100000000005510000000000141000000000000004000000009510000000000c11010000000002101000000000000500000000161020000000016100000000000e10100000000151000000000000000000000000000100000001091000000000000002000000001210000000000000050000000016101
  | 8, 10 => 0xa101000000011510000000000000030000000000001000000001610000000000000020000000012102000000000000200000000c51000000000000004000000000000200000000000010000000000004000000000000200000000000020000000016100000000000000200000000021000000000014100000000001610000000000c1100000000000a10100000000000010000000000004000000008510000000000c51000000000000004000000000000000000000021000000000000004000000000000400000000c5100
  | 8, 11 => 0xe10000000000000010000000000000000000001410000000000411000000000000000000000000000500000000161010000000012100000000000000500000000061000000000000002000000000000100000000021000000000014102000000000a10000000000000030000000000003000000001210100000000000000000000002100000000010d1000000000016100000000004110200000000061000000000000004000000000000100000000000010000000000001000000004110000000000000010000000000001
  | 8, 12 => 0x2000000000000100000000c510000000000941000000000081100000000010810000000000000040000000041100000000000000300000000c1100000000000610000000000121020000000014101000000000000200000000c1101000000000e100000000000000200000000000020000000016101000000000000300000000c5100000000000e101000000001210000000000021000000000000002000000001410000000000c91000000000000002000000001410100000000c1100000000000a1000000000012100
  | 8, 13 => 0xc510000000000000030000000000005000000000e1020000000000000000000001410000000000141020000000000002000000000e1000000000000001000000000610000000000000040000000000002000000001410000000000d51000000000000005000000001610000000000000050000000041102000000000000200000000000020000000041100000000000000500000000d510000000000000050000000000004000000004110000000000000050000000016100000000000a10000000000411000000000000003
  | 8, 14 => 0x200000000c5100000000001210000000000000010000000000005000000000000200000000121010000000016100000000004110000000000141010000000000001000000000210000000000000020000000000002000000000000400000000c11000000000000002000000011410000000000121020000000014100000000000e100000000000000100000000c1100000000010d10000000000000040000000000000000000010010000000000121000000000080100000000000a100000000000e10000000000c1100
  | 8, 15 => 0x5510000000001051000000000000001000000001410200000000021000000000012101000000001610000000000c910000000000c11000000000016100000000000000500000001091000000000014102000000000000100000000411000000000080100000000000000000000000000040000000000000000000000210000000000000050000000000005000000000000500000001051000000000000005000000000610000000000000000000000000001000000000000300000000c510000000000000010000000095100
  | 8, 16 => 0x30000000000004000000000e101000000000000100000000061000000000000001000000000210200000000000050000000000002000000001210200000000c1100000000010910000000000000030000000000004000000001210000000000000050000000000001000000000e100000000010510000000000000020000000012100000000000a1010000000000002000000001210000000000941000000000000002000000000a1000000000000001000000001210000000000000020000000000002000000000a100
  | 8, 17 => 0x41100000000000210100000000c11010000000012100000000001610000000000411000000000115100000000000e1010000000000001000000001410200000000000050000000085100000000000000400000000411000000000014100000000000210000000000000020000000081100000000010d100000000000210100000000000050000000000005000000000000100000000c510000000001011000000000000001000000000a100000000000a1000000000041102000000011510000000000c11010000000002100
  | 8, 18 => 0x6100000000000a101000000000610000000000121000000000016100000000000a100000000000000100000000000010000000000002000000010d100000000001210000000000c11000000000006100000000000e1020000000000002000000000e1000000000000001000000000e1000000000000004000000001410000000000000010000000006100000000010d100000000000610200000000c51000000000002102000000001410100000000000050000000000001000000000000400000000000010000000002100
  | 8, 19 => 0x4110000000000c1100
  | 9, 0 => 0x10000000000002000000000000000000000000020000000000001000000000000200000000000010000000000000000000000000100000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000002000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_89 roots_89 5 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 55 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 55 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 476 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 476 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 430 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 430 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282346559300616076421463860190380032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101783__k11_aux

theorem PEqualNP.Outside.V_meta_101783__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300616076421463860190380032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300616076421463860190380032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101783__k11_aux.upper, PEqualNP.Outside.V_meta_101783__k11_aux.lower⟩
